import Kraken.AArch64.OmniSemantics
/-!
# Kraken AArch64: straight-line XXH32 exactly-32-byte routine
Slug kraken-aarch64-xxg32-32byte-correct. Exactly 32 bytes as eight
little-endian u32 lanes l0..l7 (low 32 bits of the window lanes),
32-bit seed (low 32 bits of the seed lane), no tail: primes
p1 = 0x9e3779b1, p2 = 0x85ebca77, p3 = 0xc2b2ae3d pinned as window
constant lanes; a0 = seed+p1+p2, a1 = seed+p2, a2 = seed,
a3 = seed-p1 (all mod 2^32, wrapping); two stripes of four rounds
acc = rotl13(acc + lane*p2) * p1 (lanes l0..l3 then l4..l7);
merge h = rotl1(c0)+rotl7(c1)+rotl12(c2)+rotl18(c3), h += 32;
avalanche h = (h ^ (h>>15))*p2; h = (h ^ (h>>13))*p3;
dg = h ^ (h>>16), zero-extended in the window output lane, framing
outside the 112-byte window. W-register (32-bit) arithmetic
throughout: every W write zero-extends, so no masking instructions
(Program A, gate208; W ops verified in pinned Kraken semantics,
new s_wadd/s_wsub/s_wmadd/s_weor_ror/s_weor_lsr step lemmas).
Upstream: xxHash specification doc/xxhash_spec.md version 0.2.0
(2023-06-29), XXH32 algorithm (Cyan4973/xxHash); equations
transcribed in the gate193/206 draft, root unchanged.
EQUATION-DIFF vs credited xxHash64 32-byte #6527 (gate200 Q5,
required): XXH32 is 32-bit seed/digest, eight 32-bit LE lanes in
two stripes, rotl13(acc+lane*0x85ebca77)*0x9e3779b1, plain
rotation-weighted merge (rotl 1/7/12/18) with NO merge rounds,
avalanche xor>>15/*0x85ebca77/xor>>13/*0xc2b2ae3d/xor>>16 --
versus #6527's 64-bit seed/digest, four 64-bit lanes in one stripe,
rotl31 rounds, four merge rounds h ^= round(0,v_i);
h=h*PRIME64_1+PRIME64_4, avalanche shifts 33/29/32; no shared root
equation, prime, rotation, lane count or seed width (family
pattern disclosed in prior_art; disclose rejected #5810 there too).
Vectors (Muse 7 xxg32_check.py, seed0): zero32 0x2ca90bd2,
bytes 0..31 0x830741c1, ff32 0xd03c6d18, zero32 seed1 0x4f528b6d.
Census clean, credited records checked; same-day re-census owed
before packaging, overlap = STOP. Scaffold: komihash routine
(gate152, accepted #6835), itself on t1ha2 gate143 / credited
#6696 frame, same Kraken pin; every identity field replaced from
scratch (rule 12), attribution and wallet fields intentionally
absent for Claude to insert.
-/

namespace Contribution

/-
Prefix proof sesi 12 MurmurHash64A tepat 32-byte AArch64
(2027-01-01), salinan Prefix MetroHash64 #6664 credited (pola prefix
generik Keccak #4997 / SipHash #6427 / xxHash64 #6527 / CityHash64
#6605): lemma langkah continuation-style atas semantik Kraken
same-pin. BUKAN bundle, TIDAK claim-ready. Namespace relatif saja,
tanpa root-qualified Contribution names (checker-limit #5685).

`Inv d r m st sp` = register X0-X30 persis fungsi `r`, `dmem = m`,
`status = st`, `SP = sp`. Lemma per bentuk instruksi statement:
  s_eor       eor dst, a, b LSL 0          -> r a ^^^ r b
  s_eor_ror   eor dst, a, b ROR k (k<64)   -> r a ^^^ ror k (r b)
              (tak dipakai rutin ini, dipertahankan dari Prefix credited)
  s_eor_lsr   eor dst, a, b LSR k (k<64)   -> r a ^^^ (r b) >> k
  s_add64     add dst, a, b LSL 0          -> r a + r b
              (tak dipakai rutin ini, dipertahankan dari Prefix credited)
  s_sub64     sub dst, a, b LSL 0          -> r a - r b (tak dipakai
              rutin ini, dipertahankan dari Prefix credited)
  s_madd      madd dst, a, b, e            -> r a * r b + r e
  s_movz      movz dst, #n LSL0            -> n
  s_ldp / s_stp                            bentuk p/q offset k generik
  s_ret, jembatan run->Eventually + layout (ev_run dkk).
Amount statement literal Int64 defeq `Int64.ofNat k` bentuk lemma.
Imm MOVZ literal Nat defeq `.int64 (Int64.ofNat n)`.
-/


set_option linter.all false


abbrev rg (a : XReg) : RegOrZr .W64 := .low (.reg a) .W64


abbrev gv (a : XReg) (d : MachineData) : BitVec 64 := d.regs.getRegOrZr (rg a)


def upd (r : XReg → BitVec 64) (a : XReg) (v : BitVec 64) : XReg → BitVec 64 :=
  fun x => if x = a then v else r x


structure Inv (d : MachineData) (r : XReg → BitVec 64) (m : DataMem)
    (st : StatusFlags) (sp : UInt64) : Prop where
  regs : ∀ a, gv a d = r a
  dmem : d.dmem = m
  status : d.status = st
  sp_eq : d.regs.SP = sp


abbrev run [Labels] (ds : List (Kraken.Sized Directive)) (d : MachineData)
    (pc : Int64) (ret : Int64 → MachineData → Effects)
    (post : MachineState → Prop) : Prop :=
  (Directives.interp ds d pc ret).All post

/-! ## Aljabar murni -/


theorem amount_ofNat_lt64 (k : Nat) (hk : k < 64) :
    (Int64.toInt (Int64.ofNat k)).toNat = k := by
  rw [Int64.toInt_ofNat_of_lt (by omega)]
  simp


theorem xzr_eq_zero (d : MachineData) :
    d.regs.getRegOrZr RegOrZr.XZR = 0#64 := by
  simp [Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, BitVec.take]

/-! ## Update register / framing -/

theorem upd_self (r : XReg → BitVec 64) (a : XReg) (v : BitVec 64) :
    upd r a v a = v := by
  simp [upd]

theorem upd_ne (r : XReg → BitVec 64) {a x : XReg} (h : x ≠ a) (v : BitVec 64) :
    upd r a v x = r x := by
  simp [upd, h]

theorem upd_upd (r : XReg → BitVec 64) (a : XReg) (v w : BitVec 64) :
    upd (upd r a v) a w = upd r a w := by
  funext x
  by_cases h : x = a <;> simp [upd, h]


theorem get_set (d : MachineData) (a b : XReg) (v : BitVec 64) :
    gv a { d with regs := d.regs.setRegOrZr (rg b) v } =
      if a = b then v else gv a d := by
  cases a <;> cases b <;>
    simp [gv, rg, Reg64s.getRegOrZr, Reg64s.getRegOrZr64, Reg64s.setRegOrZr,
      Reg64s.setRegOrZr64, Reg64s.setXReg, Reg64s.getXReg, RegOrZr.base,
      BitVec.take]


theorem sp_set (d : MachineData) (b : XReg) (v : BitVec 64) :
    ({ d with regs := d.regs.setRegOrZr (rg b) v } : MachineData).regs.SP =
      d.regs.SP := by
  cases b <;>
    simp [rg, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setXReg]


theorem inv_set {d : MachineData} {r : XReg → BitVec 64} {m : DataMem}
    {st : StatusFlags} {sp : UInt64} (h : Inv d r m st sp) (b : XReg)
    (v : BitVec 64) :
    Inv { d with regs := d.regs.setRegOrZr (rg b) v } (upd r b v) m st sp where
  regs a := by
    rw [get_set]
    by_cases hab : a = b <;> simp [upd, hab, h.regs a]
  dmem := h.dmem
  status := h.status
  sp_eq := by rw [sp_set]; exact h.sp_eq

/-! ## Lemma langkah per opcode inti -/

variable [Labels] {ds : List (Kraken.Sized Directive)} {d : MachineData}
  {r : XReg → BitVec 64} {m : DataMem} {st : StatusFlags} {sp : UInt64}
  {pc : Int64} {sz : Nat} {ret : Int64 → MachineData → Effects}
  {post : MachineState → Prop}


theorem run_nil : run ([] : List (Kraken.Sized Directive)) d pc ret post =
    (ret pc d).All post :=
  rfl


theorem s_eor (dst a b : XReg) (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (r a ^^^ r b)) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W64, .EOR_s (rg dst) (rg a)
      { reg := rg b, amount := 0, shift := .LSL }⟩, sz⟩ :: ds) d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, ShiftRegExpr.interp, MachineData.setRegOrZr]
  have ha : d.regs.getRegOrZr (rg a) = r a := h.regs a
  have hb : d.regs.getRegOrZr (rg b) = r b := h.regs b
  rw [ha, hb]
  rw [show (Int64.toInt (0 : Int64)).toNat = 0 from rfl,
    BitVec.shiftLeft_zero]
  exact k _ (inv_set h dst _)



theorem s_and (dst a b : XReg) (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (r a &&& r b)) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W64, .AND_s (rg dst) (rg a)
      { reg := rg b, amount := 0, shift := .LSL }⟩, sz⟩ :: ds) d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, ShiftRegExpr.interp, MachineData.setRegOrZr]
  have ha : d.regs.getRegOrZr (rg a) = r a := h.regs a
  have hb : d.regs.getRegOrZr (rg b) = r b := h.regs b
  rw [ha, hb]
  rw [show (Int64.toInt (0 : Int64)).toNat = 0 from rfl,
    BitVec.shiftLeft_zero]
  exact k _ (inv_set h dst _)




theorem s_add64 (dst a b : XReg) (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (r a + r b)) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W64, .ADD_s (rg dst) (rg a)
      { reg := rg b, amount := 0, shift := .LSL }⟩, sz⟩ :: ds) d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, ShiftRegExpr.interp, MachineData.setRegOrZr]
  have ha : d.regs.getRegOrZr (rg a) = r a := h.regs a
  have hb : d.regs.getRegOrZr (rg b) = r b := h.regs b
  rw [ha, hb]
  rw [show (Int64.toInt (0 : Int64)).toNat = 0 from rfl,
    BitVec.shiftLeft_zero]
  exact k _ (inv_set h dst _)





theorem s_eor_lsr (dst a b : XReg) (k' : Nat) (hk : k' < 64)
    (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (r a ^^^ BitVec.ushiftRight (r b) k')) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W64, .EOR_s (rg dst) (rg a)
      { reg := rg b, amount := Int64.ofNat k', shift := .LSR }⟩, sz⟩ :: ds)
      d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, ShiftRegExpr.interp, MachineData.setRegOrZr]
  have ha : d.regs.getRegOrZr (rg a) = r a := h.regs a
  have hb : d.regs.getRegOrZr (rg b) = r b := h.regs b
  rw [ha, hb, amount_ofNat_lt64 k' hk]
  exact k _ (inv_set h dst _)



/-- 32-bit register operand (low half, zero-extending writes). -/
abbrev rw (a : XReg) : RegOrZr .W32 := .low (.reg a) .W32

theorem tkzx (x : BitVec 32) : (x.zeroExtend 64).take 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take, BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt]

theorem tk0 : (BitVec.ofNat 64 0).take 32 = 0 := rfl

theorem tk32 : (BitVec.ofNat 64 32).take 32 = 32 := rfl

theorem add0 (x : BitVec 32) : x + 0 = x := by simp

theorem xor0 (x : BitVec 32) : (0 : BitVec 32) ^^^ x = x := by simp

theorem ror0aux : ∀ n, (0 : BitVec 32).rotateRightAux n = 0 := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => simp [BitVec.rotateRightAux]

theorem ror0 (k : Nat) : (0 : BitVec 32).rotateRight k = 0 := by
  show (0 : BitVec 32).rotateRightAux (k % 32) = 0
  exact ror0aux _

theorem get_w (d : MachineData) (r : XReg -> BitVec 64) (a : XReg)
    (h : gv a d = r a) : d.regs.getRegOrZr (rw a) = (r a).take 32 := by
  have h64 : d.regs.getRegOrZr64 (.reg a) = r a := by
    have := h
    simp only [gv, rg, Reg64s.getRegOrZr, RegOrZr.base] at this
    simpa [BitVec.take] using this
  simp [rw, Reg64s.getRegOrZr, RegOrZr.base, h64]

theorem get_set_w (d : MachineData) (a b : XReg) (v : BitVec 32) :
    gv a { d with regs := d.regs.setRegOrZr (rw b) v } =
      if a = b then v.zeroExtend 64 else gv a d := by
  cases a <;> cases b <;>
    simp [gv, rg, rw, Reg64s.getRegOrZr, Reg64s.getRegOrZr64,
      Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setXReg,
      Reg64s.getXReg, RegOrZr.base, BitVec.take]

theorem sp_set_w (d : MachineData) (b : XReg) (v : BitVec 32) :
    ({ d with regs := d.regs.setRegOrZr (rw b) v } : MachineData).regs.SP =
      d.regs.SP := by
  cases b <;>
    simp [rw, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setXReg]

theorem inv_set_w {d : MachineData} {r : XReg -> BitVec 64} {m : DataMem}
    {st : StatusFlags} {sp : UInt64} (h : Inv d r m st sp) (b : XReg)
    (v : BitVec 32) :
    Inv { d with regs := d.regs.setRegOrZr (rw b) v }
      (upd r b (v.zeroExtend 64)) m st sp where
  regs a := by
    rw [get_set_w]
    by_cases hab : a = b <;> simp [upd, hab, h.regs a]
  dmem := h.dmem
  status := h.status
  sp_eq := by rw [sp_set_w]; exact h.sp_eq

theorem s_wadd (dst a b : XReg) (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (((r a).take 32 + (r b).take 32).zeroExtend 64)) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W32, .ADD_s (rw dst) (rw a)
      { reg := rw b, amount := 0, shift := .LSL }⟩, sz⟩ :: ds) d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, ShiftRegExpr.interp, MachineData.setRegOrZr]
  rw [get_w d r a (h.regs a), get_w d r b (h.regs b)]
  rw [show (Int64.toInt (0 : Int64)).toNat = 0 from rfl, BitVec.shiftLeft_zero]
  exact k _ (inv_set_w h dst _)

theorem s_wsub (dst a b : XReg) (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (((r a).take 32 - (r b).take 32).zeroExtend 64)) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W32, .SUB_s (rw dst) (rw a)
      { reg := rw b, amount := 0, shift := .LSL }⟩, sz⟩ :: ds) d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, ShiftRegExpr.interp, MachineData.setRegOrZr]
  rw [get_w d r a (h.regs a), get_w d r b (h.regs b)]
  rw [show (Int64.toInt (0 : Int64)).toNat = 0 from rfl, BitVec.shiftLeft_zero]
  exact k _ (inv_set_w h dst _)

theorem s_wmadd (dst a b e : XReg) (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (((r a).take 32 * (r b).take 32 + (r e).take 32).zeroExtend 64)) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W32, .MADD (rw dst) (rw a) (rw b) (rw e)⟩, sz⟩ :: ds)
      d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, MachineData.setRegOrZr]
  rw [get_w d r a (h.regs a), get_w d r b (h.regs b), get_w d r e (h.regs e)]
  exact k _ (inv_set_w h dst _)

theorem s_weor_ror (dst a b : XReg) (k' : Nat) (hk : k' < 64)
    (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (((r a).take 32 ^^^ ((r b).take 32).rotateRight k').zeroExtend 64)) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W32, .EOR_s (rw dst) (rw a)
      { reg := rw b, amount := Int64.ofNat k', shift := .ROR }⟩, sz⟩ :: ds)
      d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, ShiftRegExpr.interp, MachineData.setRegOrZr]
  rw [get_w d r a (h.regs a), get_w d r b (h.regs b), amount_ofNat_lt64 k' hk]
  exact k _ (inv_set_w h dst _)

theorem s_weor_lsr (dst a b : XReg) (k' : Nat) (hk : k' < 64)
    (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (((r a).take 32 ^^^ BitVec.ushiftRight ((r b).take 32) k').zeroExtend 64)) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W32, .EOR_s (rw dst) (rw a)
      { reg := rw b, amount := Int64.ofNat k', shift := .LSR }⟩, sz⟩ :: ds)
      d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, ShiftRegExpr.interp, MachineData.setRegOrZr]
  rw [get_w d r a (h.regs a), get_w d r b (h.regs b), amount_ofNat_lt64 k' hk]
  exact k _ (inv_set_w h dst _)

theorem s_madd (dst a b e : XReg) (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (r a * r b + r e)) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W64, .MADD (rg dst) (rg a) (rg b) (rg e)⟩, sz⟩ :: ds)
      d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, MachineData.setRegOrZr]
  have ha : d.regs.getRegOrZr (rg a) = r a := h.regs a
  have hb : d.regs.getRegOrZr (rg b) = r b := h.regs b
  have he : d.regs.getRegOrZr (rg e) = r e := h.regs e
  rw [ha, hb, he]
  exact k _ (inv_set h dst _)



theorem s_umulh (dst a b : XReg) (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst
      ((BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits)
        ((r a).unsigned * (r b).unsigned)).extractLsb'
        RegWidth.W64.bits RegWidth.W64.bits)) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W64, .UMULH (rg dst) (rg a) (rg b)⟩, sz⟩ :: ds)
      d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, MachineData.setRegOrZr]
  have ha : d.regs.getRegOrZr (rg a) = r a := h.regs a
  have hb : d.regs.getRegOrZr (rg b) = r b := h.regs b
  rw [ha, hb]
  exact k _ (inv_set h dst _)




/-! ## Jembatan register SP-form / alamat / byte -/


theorem getRegOrSp_rg (d : MachineData) (a : XReg) :
    d.regs.getRegOrSp ((a : RegOrSp .W64)) = gv a d := by
  cases a <;>
    simp [gv, rg, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, Reg64s.getRegOrZr,
      Reg64s.getRegOrZr64, Reg64s.getXReg, RegOrZr.base, RegOrSp.base,
      BitVec.take]


theorem setRegOrSp_rg (d : MachineData) (a : XReg) (v : BitVec 64) :
    d.regs.setRegOrSp ((a : RegOrSp .W64)) v =
      d.regs.setRegOrZr (rg a) v := by
  cases a <;>
    simp [rg, Reg64s.setRegOrSp, Reg64s.setRegOrSp64, Reg64s.setRegOrZr,
      Reg64s.setRegOrZr64, Reg64s.setXReg, RegOrZr.base, RegOrSp.base]


theorem ofInt_natCast (k : Nat) :
    BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem addr_ofInt_add (base : BitVec 64) (k : Nat) :
    BitVec.ofInt 64 (base.toInt + (k : Int)) = base + BitVec.ofNat 64 k := by
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, ofInt_natCast]


theorem loadInt_lane {m : DataMem} {a : BitVec 64} {v : BitVec 64}
    (h : Mem.loadBytes m a 8 = some (Int.toBytes 8 v.toNat)) :
    Mem.loadInt m a 8 = some (v.toNat : Int) := by
  unfold Mem.loadInt
  rw [h]
  simp only [Option.map_some]
  congr 1
  rw [ofBytes_toBytes]
  show (v.toNat : Int) % (2 : Int) ^ (8 * 8) = (v.toNat : Int)
  rw [show (2 : Int) ^ (8 * 8) = 18446744073709551616 by decide]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr v.isLt)

theorem ofInt_toNat (v : BitVec 64) :
    BitVec.ofInt 64 (v.toNat : Int) = v := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt, Nat.mod_eq_of_lt v.isLt]


theorem inv_dmem_eq {d : MachineData} {r : XReg → BitVec 64} {m m' : DataMem}
    {st : StatusFlags} {sp : UInt64} (h : Inv d r m st sp)
    (hd : d.dmem = m') : Inv { d with dmem := m' } r m' st sp :=
  ⟨h.regs, rfl, h.status, h.sp_eq⟩

/-! ## MOVZ / MOVK / SUB_s xzr -/


theorem s_movz (dst : XReg) (n : Nat) (hn : n < 65536)
    (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (BitVec.ofNat 64 n)) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W64, .MOVZ (rg dst) (.int64 (Int64.ofNat n)) .LSL0⟩, sz⟩
      :: ds) d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, ConstExpr.interp, MachineData.setRegOrZr]
  have hval : (BitVec.ofInt RegWidth.W64.bits (Int64.toInt (Int64.ofNat n))
        &&& 0xFFFF#RegWidth.W64.bits) <<< (MovShift.LSL0 (w := .W64)).toNat
      = BitVec.ofNat 64 n := by
    rw [Int64.toInt_ofNat_of_lt (by omega)]
    show (BitVec.ofInt 64 (n : Int) &&& 0xFFFF#64) <<< 0 = BitVec.ofNat 64 n
    simp only [BitVec.shiftLeft_zero]
    rw [ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
      show (0xFFFF#64).toNat = 65535 from rfl]
    rw [show (65535 : Nat) = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]
  rw [hval]
  exact k _ (inv_set h dst _)

/-! ## Load/store (bentuk p/q + singleton statement) -/


theorem s_ldp (a b bs : XReg) (k : Nat) (hk : k < 9223372036854775808)
    (v1 v2 : BitVec 64) (h : Inv d r m st sp)
    (h1 : Mem.loadBytes m (r bs + BitVec.ofNat 64 k) 8 =
      some (Int.toBytes 8 v1.toNat))
    (h2 : Mem.loadBytes m (r bs + BitVec.ofNat 64 (k + 8)) 8 =
      some (Int.toBytes 8 v2.toNat))
    (cont : ∀ d', Inv d' (upd (upd r a v1) b v2) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W64, .LDP (rg a) (rg b)
      { base := ((bs : RegOrSp .W64)),
        off := .imm { imm := .int64 (Int64.ofNat k), index := none } }⟩, sz⟩
      :: ds) d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, AddrExpr.checkSPAlignment, AddrExpr.eval,
    MachineData.load, ConstExpr.interp, MachineData.setRegOrZr, BitVec.signed,
    MemWidth.bytes, MemWidth.bits]
  rw [getRegOrSp_rg, h.regs bs, Int64.toInt_ofNat_of_lt hk, addr_ofInt_add,
    h.dmem, loadInt_lane h1]
  simp only [Effects.All]
  have haddr2 : r bs + BitVec.ofNat 64 k + RegWidth.W64.bytesv =
      r bs + BitVec.ofNat 64 (k + 8) := by
    show r bs + BitVec.ofNat 64 k + 8#64 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [haddr2, loadInt_lane h2]
  simp only [Effects.All, ofInt_toNat]
  exact cont _ (inv_dmem_eq (inv_set (inv_set h a v1) b v2) h.dmem)


theorem s_stp (a b bs : XReg) (k : Nat) (hk : k < 9223372036854775808)
    (h : Inv d r m st sp)
    (h1 : ∃ i, Mem.loadInt m (r bs + BitVec.ofNat 64 k) 8 = some i)
    (h2 : ∃ i, Mem.loadInt
      (Mem.storeInt m (r bs + BitVec.ofNat 64 k) 8 (r a).toInt)
      (r bs + BitVec.ofNat 64 (k + 8)) 8 = some i)
    (cont : ∀ d', Inv d' r
        (Mem.storeInt
          (Mem.storeInt m (r bs + BitVec.ofNat 64 k) 8 (r a).toInt)
          (r bs + BitVec.ofNat 64 (k + 8)) 8 (r b).toInt) st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W64, .STP (rg a) (rg b)
      { base := ((bs : RegOrSp .W64)),
        off := .imm { imm := .int64 (Int64.ofNat k), index := none } }⟩, sz⟩
      :: ds) d pc ret post := by
  obtain ⟨i1, hi1⟩ := h1
  obtain ⟨i2, hi2⟩ := h2
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, AddrExpr.checkSPAlignment, AddrExpr.eval,
    MachineData.store, ConstExpr.interp, BitVec.signed, MemWidth.bytes,
    MemWidth.bits]
  have ha : d.regs.getRegOrZr (rg a) = r a := h.regs a
  have hb : d.regs.getRegOrZr (rg b) = r b := h.regs b
  rw [ha, hb, getRegOrSp_rg, h.regs bs, Int64.toInt_ofNat_of_lt hk,
    addr_ofInt_add, h.dmem, hi1]
  simp only [Effects.All]
  have haddr2 : r bs + BitVec.ofNat 64 k + RegWidth.W64.bytesv =
      r bs + BitVec.ofNat 64 (k + 8) := by
    show r bs + BitVec.ofNat 64 k + 8#64 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [haddr2, hi2]
  simp only [Effects.All]
  refine cont _ ⟨?_, rfl, h.status, h.sp_eq⟩
  intro x
  exact h.regs x

/-! ## Jembatan run -> Eventually + layout (tahap 6) -/


theorem ev_run [layout : Layout] {ex : Executable}
    {post : MachineState → Prop} {d : MachineData} {pc : Int64}
    {ds : List (Kraken.Sized Directive)}
    (hds : ex.directivesFromAddress pc = ds)
    (h : @run ex.labels ds d pc (fun pc' d' => Effects.done ⟨d', pc'⟩)
      (fun s => Eventually (straightlineStep ex) post s)) :
    Eventually (straightlineStep ex) post ⟨d, pc⟩ := by
  apply step_cps
  show straightlineStep ex ⟨d, pc⟩ _
  unfold straightlineStep Executable.straightline
  rw [hds]
  exact h


theorem directivesFrom_addrOf {ex : Executable} {j : Nat}
    (hfresh : ∀ k, k < j → ex.addrOf k ≠ ex.addrOf j) :
    ex.directivesFromAddress (ex.addrOf j) = ex.program.drop j := by
  unfold Kraken.Executable.directivesFromAddress
  rw [Kraken.Executable.withAddresses_dropWhile_addrOf ex j j rfl hfresh]
  show List.map (fun x => x.toSized) (List.drop j ex.withAddresses) =
    List.drop j ex.program
  rw [List.map_drop]
  obtain ⟨sa, prog⟩ := ex
  exact congrArg (List.drop j)
    (Kraken.Executable.withAddresses_map_snd prog sa)


theorem ofNat_inj {m n : Nat} (h : Int64.ofNat m = Int64.ofNat n)
    (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) : m = n := by
  have h2 := congrArg Int64.toBitVec h
  simp only [Int64.toBitVec_ofNat'] at h2
  have h3 := congrArg BitVec.toNat h2
  simpa [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] using h3


theorem addrOf_ne_of_sizeBefore_lt {ex : Executable} {k j : Nat}
    (h : ex.sizeBefore k < ex.sizeBefore j)
    (hj : ex.sizeBefore j < 2 ^ 64) :
    ex.addrOf k ≠ ex.addrOf j := by
  intro heq
  unfold Kraken.Executable.addrOf at heq
  have h2 : Int64.ofNat (ex.sizeBefore k) = Int64.ofNat (ex.sizeBefore j) :=
    (Int64.add_right_inj _).mp heq
  have h3 := ofNat_inj h2 (by omega) hj
  omega


theorem sizeBefore_lt_of_pos {ex : Executable} {k j : Nat} (hkj : k < j)
    {c : Kraken.Sized Directive} (hc : ex.program[k]? = some c)
    (hpos : 0 < c.size) :
    ex.sizeBefore k < ex.sizeBefore j := by
  calc ex.sizeBefore k < ex.sizeBefore k + c.size := by omega
    _ = ex.sizeBefore (k + 1) :=
        (Kraken.Executable.sizeBefore_succ ex hc).symm
    _ ≤ ex.sizeBefore j :=
        Kraken.Executable.sizeBefore_mono ex hkj


theorem layout_program_get [layout : Layout] {prog : Program}
    {k : Nat} {dir : Directive} (h : prog[k]? = some dir) :
    (layout prog).program[k]? =
      some ⟨dir, layout.size dir k⟩ := by
  show (prog.mapIdx (fun i directive =>
    ({ directive, size := layout.size directive i } :
      Kraken.Sized Directive)))[k]? = _
  rw [List.getElem?_mapIdx, h]
  rfl


theorem layout_instr_size_pos [layout : Layout] (i : Instr) (k : Nat) :
    0 < layout.size (.instr i) k :=
  layout.instrSize_pos k


theorem labels_label_eq_addrOf {ex : Executable} {l : Label} {j : Nat}
    (hhead : ∃ c, ex.program[j]? = some c ∧ c.directive = .label l)
    (hprior : ∀ k, k < j → ∀ c, ex.program[k]? = some c →
      c.directive ≠ .label l) :
    ex.labels.label l = ex.addrOf j := by
  obtain ⟨c, hc, hcl⟩ := hhead
  have hlen : j < ex.withAddresses.length := by
    have h1 : j < ex.program.length :=
      List.getElem?_eq_some_iff.mp hc |>.1
    have h2 : ex.withAddresses.length = ex.program.length := by
      obtain ⟨sa, prog⟩ := ex
      have := congrArg List.length
        (Kraken.Executable.withAddresses_map_snd prog sa)
      simpa using this
    omega
  have hget : ex.withAddresses[j] = { c with addr := ex.addrOf j } := by
    have h := Kraken.Executable.getElem?_withAddresses_eq ex j
    rw [hc] at h
    simp only [Option.map_some] at h
    exact Option.some.inj (by
      rw [← List.getElem?_eq_getElem hlen]; exact h)
  have hfind : ex.withAddresses.findSome?
      (fun x : Kraken.Addressable Directive =>
        if x.directive = .label l then some x.addr else none) =
      some (ex.addrOf j) := by
    rw [List.findSome?_eq_some_iff]
    refine ⟨ex.withAddresses.take j, { c with addr := ex.addrOf j },
      ex.withAddresses.drop (j + 1), ?_, ?_, ?_⟩
    · rw [← hget]
      exact Eq.trans (List.take_append_drop j ex.withAddresses).symm
        (by rw [List.drop_eq_getElem_cons hlen])
    · simp [hcl]
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hij : i < j := by
        have := List.length_take (l := ex.withAddresses) (i := j)
        omega
      rw [List.getElem_take]
      have hgi := Kraken.Executable.getElem?_withAddresses_eq ex i
      obtain ⟨ci, hci⟩ : ∃ ci, ex.program[i]? = some ci :=
        ⟨ex.program[i]'(by
          have h1 : j < ex.program.length :=
            List.getElem?_eq_some_iff.mp hc |>.1
          omega),
         List.getElem?_eq_getElem _⟩
      rw [hci] at hgi
      simp only [Option.map_some] at hgi
      have hxi : ex.withAddresses[i]'(by omega) =
          { ci with addr := ex.addrOf i } :=
        Option.some.inj (by
          rw [← List.getElem?_eq_getElem (show i < ex.withAddresses.length by omega)]
          exact hgi)
      rw [hxi]
      simp [hprior i hij ci hci]
  unfold Executable.labels
  simp only [hfind, Option.getD_some]



theorem addrOf_ne_layout_instr [layout : Layout] {prog : Program}
    {k j : Nat} (hkj : k < j) {i : Instr}
    (hk : prog[k]? = some (.instr i))
    (hj : (layout prog).sizeBefore j < 2 ^ 64) :
    (layout prog).addrOf k ≠ (layout prog).addrOf j :=
  addrOf_ne_of_sizeBefore_lt
    (sizeBefore_lt_of_pos hkj (layout_program_get hk)
      (layout_instr_size_pos i k)) hj



theorem inv_congr_r {d : MachineData} {r r' : XReg → BitVec 64}
    {m : DataMem} {st : StatusFlags} {sp : UInt64}
    (h : Inv d r m st sp) (heq : r = r') : Inv d r' m st sp :=
  heq ▸ h

theorem s_ret (h : Inv d r m st sp)
    (k : ∀ d', Inv d' r m st sp →
      (ret (Int64.ofInt (r .X30).signed) d').All post) :
    run (⟨.instr ⟨.W64, .RET .X30⟩, sz⟩ :: ds) d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp]
  rw [show d.regs.getRegOrZr (rg .X30) = r .X30 from h.regs .X30]
  exact k d h




set_option linter.all false


theorem get?_storeBytes8_in {m : DataMem} {a : BitVec 64} {bs : List UInt8}
    (hlen : bs.length = 8) {i : Nat} (hi : i < 8) :
    (Mem.storeBytes m a bs).get? (a + BitVec.ofNat 64 i) = bs[i]? := by
  simp only [Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  rw [← Std.ExtHashMap.get?_eq_getElem?,
    get?_At_idx bs a i (by omega) (by omega)]
  simp [List.getElem?_eq_getElem, hlen, hi]


theorem get?_storeBytes8_out {m : DataMem} {a p : BitVec 64} {bs : List UInt8}
    (hlen : bs.length = 8) (h : 8 ≤ (p - a).toNat) :
    (Mem.storeBytes m a bs).get? p = m.get? p := by
  simp only [Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  rw [get?_At bs a p (by omega), List.getElem?_eq_none (by omega)]
  simp


theorem get?_storeBytes_some {m : DataMem} {a p : BitVec 64} {bs : List UInt8}
    {b : UInt8} (h : m.get? p = some b) :
    ∃ b', (Mem.storeBytes m a bs).get? p = some b' := by
  simp only [Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  have h' : m[p]? = some b := h
  rw [h']
  cases (bs.At a)[p]? <;> simp


theorem toBytes_toInt_eq (v : BitVec 64) :
    Int.toBytes 8 v.toInt = Int.toBytes 8 (v.toNat : Int) := by
  rw [← Int.toBytes_emod 8 v.toInt, ← Int.toBytes_emod 8 (v.toNat : Int)]
  congr 1
  show v.toInt.take (8 * 8) = (v.toNat : Int).take (8 * 8)
  simp only [Int.take]
  rw [show (2 : Int) ^ (8 * 8) = 18446744073709551616 by decide,
    BitVec.toInt_eq_toNat_bmod]
  simp only [Int.bmod]
  split <;> omega


theorem loadBytes8_eq {m : DataMem} {a : BitVec 64} :
    Mem.loadBytes m a 8 = (do
      let b0 ← m.get? (a + BitVec.ofNat 64 0)
      let b1 ← m.get? (a + BitVec.ofNat 64 1)
      let b2 ← m.get? (a + BitVec.ofNat 64 2)
      let b3 ← m.get? (a + BitVec.ofNat 64 3)
      let b4 ← m.get? (a + BitVec.ofNat 64 4)
      let b5 ← m.get? (a + BitVec.ofNat 64 5)
      let b6 ← m.get? (a + BitVec.ofNat 64 6)
      let b7 ← m.get? (a + BitVec.ofNat 64 7)
      pure [b0, b1, b2, b3, b4, b5, b6, b7]) := rfl


theorem get?_of_loadBytes8 {m : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : Mem.loadBytes m a 8 = some bs) {i : Nat} (hi : i < 8) :
    m.get? (a + BitVec.ofNat 64 i) = bs[i]? := by
  have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rw [loadBytes8_eq] at h
  cases e0 : m.get? (a + BitVec.ofNat 64 0) with
  | none => rw [e0] at h; simp at h
  | some b0 =>
  cases e1 : m.get? (a + BitVec.ofNat 64 1) with
  | none => rw [e0, e1] at h; simp at h
  | some b1 =>
  cases e2 : m.get? (a + BitVec.ofNat 64 2) with
  | none => rw [e0, e1, e2] at h; simp at h
  | some b2 =>
  cases e3 : m.get? (a + BitVec.ofNat 64 3) with
  | none => rw [e0, e1, e2, e3] at h; simp at h
  | some b3 =>
  cases e4 : m.get? (a + BitVec.ofNat 64 4) with
  | none => rw [e0, e1, e2, e3, e4] at h; simp at h
  | some b4 =>
  cases e5 : m.get? (a + BitVec.ofNat 64 5) with
  | none => rw [e0, e1, e2, e3, e4, e5] at h; simp at h
  | some b5 =>
  cases e6 : m.get? (a + BitVec.ofNat 64 6) with
  | none => rw [e0, e1, e2, e3, e4, e5, e6] at h; simp at h
  | some b6 =>
  cases e7 : m.get? (a + BitVec.ofNat 64 7) with
  | none => rw [e0, e1, e2, e3, e4, e5, e6, e7] at h; simp at h
  | some b7 =>
    rw [e0, e1, e2, e3, e4, e5, e6, e7] at h; simp at h
    subst h
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all


theorem loadBytes8_of_get? {m : DataMem} {a : BitVec 64} {bs : List UInt8}
    (hlen : bs.length = 8)
    (h : ∀ i, i < 8 → m.get? (a + BitVec.ofNat 64 i) = bs[i]?) :
    Mem.loadBytes m a 8 = some bs := by
  have e0 := h 0 (by omega); have e1 := h 1 (by omega)
  have e2 := h 2 (by omega); have e3 := h 3 (by omega)
  have e4 := h 4 (by omega); have e5 := h 5 (by omega)
  have e6 := h 6 (by omega); have e7 := h 7 (by omega)
  cases bs with
  | nil => simp at hlen
  | cons b0 bs =>
  cases bs with
  | nil => simp at hlen
  | cons b1 bs =>
  cases bs with
  | nil => simp at hlen
  | cons b2 bs =>
  cases bs with
  | nil => simp at hlen
  | cons b3 bs =>
  cases bs with
  | nil => simp at hlen
  | cons b4 bs =>
  cases bs with
  | nil => simp at hlen
  | cons b5 bs =>
  cases bs with
  | nil => simp at hlen
  | cons b6 bs =>
  cases bs with
  | nil => simp at hlen
  | cons b7 bs =>
  cases bs with
  | nil => rw [loadBytes8_eq, e0, e1, e2, e3, e4, e5, e6, e7]; simp
  | cons b8 bs => simp at hlen


theorem loadInt_exists_of_mapped {m : DataMem} {a : BitVec 64}
    (h : ∀ i, i < 8 → ∃ b, m.get? (a + BitVec.ofNat 64 i) = some b) :
    ∃ v, Mem.loadInt m a 8 = some v := by
  obtain ⟨b0, e0⟩ := h 0 (by omega); obtain ⟨b1, e1⟩ := h 1 (by omega)
  obtain ⟨b2, e2⟩ := h 2 (by omega); obtain ⟨b3, e3⟩ := h 3 (by omega)
  obtain ⟨b4, e4⟩ := h 4 (by omega); obtain ⟨b5, e5⟩ := h 5 (by omega)
  obtain ⟨b6, e6⟩ := h 6 (by omega); obtain ⟨b7, e7⟩ := h 7 (by omega)
  refine ⟨Int.ofBytes [b0, b1, b2, b3, b4, b5, b6, b7], ?_⟩
  unfold Mem.loadInt
  rw [loadBytes8_eq, e0, e1, e2, e3, e4, e5, e6, e7]
  rfl


theorem lane_out {h : BitVec 64} {i j t : Nat} (hij : i < j) (hj : j < 14)
    (ht : t < 8) :
    8 ≤ ((h + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 t) -
      (h + BitVec.ofNat 64 (8 * j))).toNat := by
  have h1 : h + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 t =
      h + BitVec.ofNat 64 (8 * i + t) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h2 : (h + BitVec.ofNat 64 (8 * i + t)) - (h + BitVec.ofNat 64 (8 * j)) =
      BitVec.ofNat 64 (8 * i + t) - BitVec.ofNat 64 (8 * j) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    rw [BitVec.add_comm h (BitVec.ofNat 64 (8 * i + t)),
      BitVec.add_assoc _ h (-h + -BitVec.ofNat 64 (8 * j)),
      ← BitVec.add_assoc h (-h) (-BitVec.ofNat 64 (8 * j)),
      ← BitVec.sub_eq_add_neg h h, BitVec.sub_self, BitVec.zero_add]
  rw [h1, h2, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * i + t < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64)]
  omega


theorem frame_out {h a : BitVec 64} {j : Nat} (hj : j < 14)
    (ha : 112 ≤ (a - h).toNat) :
    8 ≤ (a - (h + BitVec.ofNat 64 (8 * j))).toNat := by
  have h1 : a - (h + BitVec.ofNat 64 (8 * j)) =
      (a - h) - BitVec.ofNat 64 (8 * j) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  have hle : BitVec.ofNat 64 (8 * j) ≤ a - h := by
    rw [BitVec.le_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64)]
    omega
  rw [h1, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64)]
  omega


theorem mapped_storeInt {m : DataMem} {a a' : BitVec 64} {v : Int}
    (h : ∀ i, i < 8 → ∃ b, m.get? (a + BitVec.ofNat 64 i) = some b) :
    ∀ i, i < 8 → ∃ b,
      (Mem.storeInt m a' 8 v).get? (a + BitVec.ofNat 64 i) = some b := by
  intro i hi
  obtain ⟨b, hb⟩ := h i hi
  unfold Mem.storeInt
  exact get?_storeBytes_some hb


theorem mapped_of_lane {m : DataMem} {h : BitVec 64} {j : Nat}
    {v : BitVec 64}
    (hj : Mem.loadBytes m (h + BitVec.ofNat 64 (8 * j)) 8 =
      some (Int.toBytes 8 v.toNat)) :
    ∀ i, i < 8 → ∃ b,
      m.get? (h + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) = some b := by
  intro i hi
  have hget := get?_of_loadBytes8 hj hi
  exact ⟨(Int.toBytes 8 v.toNat)[i]'(by
    rw [Int.toBytes_length]; omega), by
    rw [hget]; exact List.getElem?_eq_getElem _⟩


def finMem (m : DataMem) (h pad dg : BitVec 64) : DataMem :=
  Mem.storeInt (Mem.storeInt m (h + BitVec.ofNat 64 96) 8 pad.toInt)
    (h + BitVec.ofNat 64 104) 8 dg.toInt

theorem fin_lane12 {m : DataMem} {h pad dg : BitVec 64} :
    Mem.loadBytes (finMem m h pad dg) (h + BitVec.ofNat 64 96) 8 =
      some (Int.toBytes 8 pad.toNat) := by
  apply loadBytes8_of_get? (Int.toBytes_length 8 _)
  intro t ht
  unfold finMem Mem.storeInt
  rw [get?_storeBytes8_out (a := h + BitVec.ofNat 64 104)
    (bs := Int.toBytes 8 dg.toInt) (Int.toBytes_length 8 _)
    (lane_out (i := 12) (j := 13) (by omega) (by omega) ht)]
  rw [get?_storeBytes8_in (Int.toBytes_length 8 _) ht, toBytes_toInt_eq]

theorem fin_lane13 {m : DataMem} {h pad dg : BitVec 64} :
    Mem.loadBytes (finMem m h pad dg) (h + BitVec.ofNat 64 104) 8 =
      some (Int.toBytes 8 dg.toNat) := by
  apply loadBytes8_of_get? (Int.toBytes_length 8 _)
  intro t ht
  unfold finMem Mem.storeInt
  rw [get?_storeBytes8_in (Int.toBytes_length 8 _) ht, toBytes_toInt_eq]


theorem fin_lane_init {m : DataMem} {h pad dg v : BitVec 64} {i : Nat}
    (hi : i < 12)
    (hinit : Mem.loadBytes m (h + BitVec.ofNat 64 (8 * i)) 8 =
      some (Int.toBytes 8 v.toNat)) :
    Mem.loadBytes (finMem m h pad dg) (h + BitVec.ofNat 64 (8 * i)) 8 =
      some (Int.toBytes 8 v.toNat) := by
  apply loadBytes8_of_get? (Int.toBytes_length 8 _)
  intro t ht
  unfold finMem Mem.storeInt
  rw [get?_storeBytes8_out (a := h + BitVec.ofNat 64 104)
    (bs := Int.toBytes 8 dg.toInt) (Int.toBytes_length 8 _)
    (lane_out (i := i) (j := 13) (by omega) (by omega) ht),
    get?_storeBytes8_out (a := h + BitVec.ofNat 64 96)
    (bs := Int.toBytes 8 pad.toInt) (Int.toBytes_length 8 _)
    (lane_out (i := i) (j := 12) (by omega) (by omega) ht)]
  exact get?_of_loadBytes8 hinit ht

theorem fin_frame {m : DataMem} {h pad dg a : BitVec 64}
    (ha : 112 ≤ (a - h).toNat) :
    Mem.loadBytes (finMem m h pad dg) a 1 =
      Mem.loadBytes m a 1 := by
  have hget : (finMem m h pad dg).get? a = m.get? a := by
    unfold finMem Mem.storeInt
    rw [get?_storeBytes8_out (a := h + BitVec.ofNat 64 104)
      (bs := Int.toBytes 8 dg.toInt) (Int.toBytes_length 8 _)
      (frame_out (j := 13) (by omega) ha),
      get?_storeBytes8_out (a := h + BitVec.ofNat 64 96)
      (bs := Int.toBytes 8 pad.toInt) (Int.toBytes_length 8 _)
      (frame_out (j := 12) (by omega) ha)]
  unfold Mem.loadBytes
  simp only [List.range_one, List.map_cons, List.map_nil, List.mapM_cons,
    List.mapM_nil]
  rw [show (a + BitVec.ofNat 64 0) = a by simp, hget]

variable {ds : List (Kraken.Sized Directive)} {d : MachineData}
  {r : XReg → BitVec 64} {m : DataMem} {st : StatusFlags} {sp : UInt64}
  {pc : Int64} {ret : Int64 → MachineData → Effects}
  {post : MachineState → Prop}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Whole 53-directive routine. -/
theorem main_run [Labels]
    {h seed l0 l1 l2 l3 l4 l5 l6 l7 p1 p2 p3 pad out0 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 g0 g1 g2 g3 dg : BitVec 64}
    (szs : Nat → Nat)
    (hh : r .X16 = h)
    (h0 : Mem.loadBytes m (h + BitVec.ofNat 64 0) 8 =
      some (Int.toBytes 8 seed.toNat))
    (h1 : Mem.loadBytes m (h + BitVec.ofNat 64 8) 8 =
      some (Int.toBytes 8 l0.toNat))
    (h2 : Mem.loadBytes m (h + BitVec.ofNat 64 16) 8 =
      some (Int.toBytes 8 l1.toNat))
    (h3 : Mem.loadBytes m (h + BitVec.ofNat 64 24) 8 =
      some (Int.toBytes 8 l2.toNat))
    (h4 : Mem.loadBytes m (h + BitVec.ofNat 64 32) 8 =
      some (Int.toBytes 8 l3.toNat))
    (h5 : Mem.loadBytes m (h + BitVec.ofNat 64 40) 8 =
      some (Int.toBytes 8 l4.toNat))
    (h6 : Mem.loadBytes m (h + BitVec.ofNat 64 48) 8 =
      some (Int.toBytes 8 l5.toNat))
    (h7 : Mem.loadBytes m (h + BitVec.ofNat 64 56) 8 =
      some (Int.toBytes 8 l6.toNat))
    (h8 : Mem.loadBytes m (h + BitVec.ofNat 64 64) 8 =
      some (Int.toBytes 8 l7.toNat))
    (h9 : Mem.loadBytes m (h + BitVec.ofNat 64 72) 8 =
      some (Int.toBytes 8 p1.toNat))
    (h10 : Mem.loadBytes m (h + BitVec.ofNat 64 80) 8 =
      some (Int.toBytes 8 p2.toNat))
    (h11 : Mem.loadBytes m (h + BitVec.ofNat 64 88) 8 =
      some (Int.toBytes 8 p3.toNat))
    (h12 : Mem.loadBytes m (h + BitVec.ofNat 64 96) 8 =
      some (Int.toBytes 8 pad.toNat))
    (h13 : Mem.loadBytes m (h + BitVec.ofNat 64 104) 8 =
      some (Int.toBytes 8 out0.toNat))
    (sp_a0 : a0 = ((seed.take 32 + p1.take 32 + p2.take 32).zeroExtend 64))
    (sp_a1 : a1 = ((seed.take 32 + p2.take 32).zeroExtend 64))
    (sp_a2 : a2 = ((seed.take 32).zeroExtend 64))
    (sp_a3 : a3 = ((seed.take 32 - p1.take 32).zeroExtend 64))
    (sp_b0 : b0 = (((l0.take 32 * p2.take 32 + a0.take 32).rotateRight 19 * p1.take 32).zeroExtend 64))
    (sp_b1 : b1 = (((l1.take 32 * p2.take 32 + a1.take 32).rotateRight 19 * p1.take 32).zeroExtend 64))
    (sp_b2 : b2 = (((l2.take 32 * p2.take 32 + a2.take 32).rotateRight 19 * p1.take 32).zeroExtend 64))
    (sp_b3 : b3 = (((l3.take 32 * p2.take 32 + a3.take 32).rotateRight 19 * p1.take 32).zeroExtend 64))
    (sp_c0 : c0 = (((l4.take 32 * p2.take 32 + b0.take 32).rotateRight 19 * p1.take 32).zeroExtend 64))
    (sp_c1 : c1 = (((l5.take 32 * p2.take 32 + b1.take 32).rotateRight 19 * p1.take 32).zeroExtend 64))
    (sp_c2 : c2 = (((l6.take 32 * p2.take 32 + b2.take 32).rotateRight 19 * p1.take 32).zeroExtend 64))
    (sp_c3 : c3 = (((l7.take 32 * p2.take 32 + b3.take 32).rotateRight 19 * p1.take 32).zeroExtend 64))
    (sp_g0 : g0 = (((c0.take 32).rotateRight 31 + (c1.take 32).rotateRight 25 + (c2.take 32).rotateRight 20 + (c3.take 32).rotateRight 14).zeroExtend 64))
    (sp_g1 : g1 = ((g0.take 32 + 32).zeroExtend 64))
    (sp_g2 : g2 = (((g1.take 32 ^^^ BitVec.ushiftRight (g1.take 32) 15) * p2.take 32).zeroExtend 64))
    (sp_g3 : g3 = (((g2.take 32 ^^^ BitVec.ushiftRight (g2.take 32) 13) * p3.take 32).zeroExtend 64))
    (sp_dg : dg = ((g3.take 32 ^^^ BitVec.ushiftRight (g3.take 32) 16).zeroExtend 64))
    (hcur0 : Inv d r m st sp)
    (cont : ∀ d' r', Inv d' r' (finMem m h pad dg) st sp → r' .X16 = h →
      (ret (Int64.ofInt (r .X30).signed) d').All post) :
    run (⟨.instr ⟨.W64, .LDP (rg .X9) (rg .X10) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 0), index := none } }⟩, szs 0⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X11) (rg .X12) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 16), index := none } }⟩, szs 1⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X13) (rg .X14) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 32), index := none } }⟩, szs 2⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X15) (rg .X17) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 48), index := none } }⟩, szs 3⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X18) (rg .X19) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 64), index := none } }⟩, szs 4⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X20) (rg .X21) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 80), index := none } }⟩, szs 5⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X22) (rg .X23) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, szs 6⟩ ::
      ⟨.instr ⟨.W64, .MOVZ (rg .X25) (.int64 (Int64.ofNat 0)) .LSL0⟩, szs 7⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X8) (rw .X9) { reg := rw .X19, amount := 0, shift := .LSL }⟩, szs 8⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X24) (rw .X8) { reg := rw .X20, amount := 0, shift := .LSL }⟩, szs 9⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X26) (rw .X9) { reg := rw .X20, amount := 0, shift := .LSL }⟩, szs 10⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X27) (rw .X9) { reg := rw .X25, amount := 0, shift := .LSL }⟩, szs 11⟩ ::
      ⟨.instr ⟨.W32, .SUB_s (rw .X28) (rw .X9) { reg := rw .X19, amount := 0, shift := .LSL }⟩, szs 12⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X10) (rw .X20) (rw .X24)⟩, szs 13⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, szs 14⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X19) (rw .X25)⟩, szs 15⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X11) (rw .X20) (rw .X26)⟩, szs 16⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, szs 17⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X26) (rw .X8) (rw .X19) (rw .X25)⟩, szs 18⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X12) (rw .X20) (rw .X27)⟩, szs 19⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, szs 20⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X27) (rw .X8) (rw .X19) (rw .X25)⟩, szs 21⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X13) (rw .X20) (rw .X28)⟩, szs 22⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, szs 23⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X28) (rw .X8) (rw .X19) (rw .X25)⟩, szs 24⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X14) (rw .X20) (rw .X24)⟩, szs 25⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, szs 26⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X19) (rw .X25)⟩, szs 27⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X15) (rw .X20) (rw .X26)⟩, szs 28⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, szs 29⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X26) (rw .X8) (rw .X19) (rw .X25)⟩, szs 30⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X17) (rw .X20) (rw .X27)⟩, szs 31⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, szs 32⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X27) (rw .X8) (rw .X19) (rw .X25)⟩, szs 33⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X18) (rw .X20) (rw .X28)⟩, szs 34⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, szs 35⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X28) (rw .X8) (rw .X19) (rw .X25)⟩, szs 36⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X24, amount := Int64.ofNat 31, shift := .ROR }⟩, szs 37⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X7) (rw .X25) { reg := rw .X26, amount := Int64.ofNat 25, shift := .ROR }⟩, szs 38⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X24) (rw .X8) { reg := rw .X7, amount := 0, shift := .LSL }⟩, szs 39⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X27, amount := Int64.ofNat 20, shift := .ROR }⟩, szs 40⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X24) (rw .X24) { reg := rw .X8, amount := 0, shift := .LSL }⟩, szs 41⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X28, amount := Int64.ofNat 14, shift := .ROR }⟩, szs 42⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X24) (rw .X24) { reg := rw .X8, amount := 0, shift := .LSL }⟩, szs 43⟩ ::
      ⟨.instr ⟨.W64, .MOVZ (rg .X8) (.int64 (Int64.ofNat 32)) .LSL0⟩, szs 44⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X24) (rw .X24) { reg := rw .X8, amount := 0, shift := .LSL }⟩, szs 45⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X24) { reg := rw .X24, amount := Int64.ofNat 15, shift := .LSR }⟩, szs 46⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X20) (rw .X25)⟩, szs 47⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X24) { reg := rw .X24, amount := Int64.ofNat 13, shift := .LSR }⟩, szs 48⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X21) (rw .X25)⟩, szs 49⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X24) (rw .X24) { reg := rw .X24, amount := Int64.ofNat 16, shift := .LSR }⟩, szs 50⟩ ::
      ⟨.instr ⟨.W64, .STP (rg .X22) (rg .X24) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, szs 51⟩ ::
      ⟨.instr ⟨.W64, .RET .X30⟩, szs 52⟩ ::
      ds) d pc ret post := by
  refine s_ldp .X9 .X10 .X16 0 (by omega) seed l0 hcur0 ?_ ?_ ?_
  · rwa [hh]
  · rwa [hh]
  intro d1 hcur1
  obtain ⟨v0, v1, hcur1, hv0, hv1⟩ : ∃ v w, Inv d1 (upd (upd (r) .X9 v) .X10 w) m st sp ∧ v = seed ∧ w = l0 := ⟨_, _, hcur1, rfl, rfl⟩
  refine s_ldp .X11 .X12 .X16 16 (by omega) l1 l2 hcur1 ?_ ?_ ?_
  · simpa [upd, hh] using h2
  · simpa [upd, hh] using h3
  intro d2 hcur2
  obtain ⟨v2, v3, hcur2, hv2, hv3⟩ : ∃ v w, Inv d2 (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v) .X12 w) m st sp ∧ v = l1 ∧ w = l2 := ⟨_, _, hcur2, rfl, rfl⟩
  refine s_ldp .X13 .X14 .X16 32 (by omega) l3 l4 hcur2 ?_ ?_ ?_
  · simpa [upd, hh] using h4
  · simpa [upd, hh] using h5
  intro d3 hcur3
  obtain ⟨v4, v5, hcur3, hv4, hv5⟩ : ∃ v w, Inv d3 (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v) .X14 w) m st sp ∧ v = l3 ∧ w = l4 := ⟨_, _, hcur3, rfl, rfl⟩
  refine s_ldp .X15 .X17 .X16 48 (by omega) l5 l6 hcur3 ?_ ?_ ?_
  · simpa [upd, hh] using h6
  · simpa [upd, hh] using h7
  intro d4 hcur4
  obtain ⟨v6, v7, hcur4, hv6, hv7⟩ : ∃ v w, Inv d4 (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v) .X17 w) m st sp ∧ v = l5 ∧ w = l6 := ⟨_, _, hcur4, rfl, rfl⟩
  refine s_ldp .X18 .X19 .X16 64 (by omega) l7 p1 hcur4 ?_ ?_ ?_
  · simpa [upd, hh] using h8
  · simpa [upd, hh] using h9
  intro d5 hcur5
  obtain ⟨v8, v9, hcur5, hv8, hv9⟩ : ∃ v w, Inv d5 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v) .X19 w) m st sp ∧ v = l7 ∧ w = p1 := ⟨_, _, hcur5, rfl, rfl⟩
  refine s_ldp .X20 .X21 .X16 80 (by omega) p2 p3 hcur5 ?_ ?_ ?_
  · simpa [upd, hh] using h10
  · simpa [upd, hh] using h11
  intro d6 hcur6
  obtain ⟨v10, v11, hcur6, hv10, hv11⟩ : ∃ v w, Inv d6 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v) .X21 w) m st sp ∧ v = p2 ∧ w = p3 := ⟨_, _, hcur6, rfl, rfl⟩
  refine s_ldp .X22 .X23 .X16 96 (by omega) pad out0 hcur6 ?_ ?_ ?_
  · simpa [upd, hh] using h12
  · simpa [upd, hh] using h13
  intro d7 hcur7
  obtain ⟨v12, v13, hcur7, hv12, hv13⟩ : ∃ v w, Inv d7 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v) .X23 w) m st sp ∧ v = pad ∧ w = out0 := ⟨_, _, hcur7, rfl, rfl⟩
  refine s_movz .X25 0 (by omega) hcur7 ?_
  intro d8 hcur8
  obtain ⟨v14, hcur8, hv14⟩ : ∃ v, Inv d8 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v) m st sp ∧ v = BitVec.ofNat 64 0 := ⟨_, hcur8, rfl⟩
  refine s_wadd .X8 .X9 .X19 hcur8 ?_
  intro d9 hcur9
  obtain ⟨v15, hcur9, hv15⟩ : ∃ v, Inv d9 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v) m st sp ∧ v = (((v0).take 32 + (v9).take 32).zeroExtend 64) := ⟨_, hcur9, rfl⟩
  refine s_wadd .X24 .X8 .X20 hcur9 ?_
  intro d10 hcur10
  obtain ⟨v16, hcur10, hv16⟩ : ∃ v, Inv d10 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v) m st sp ∧ v = (((v15).take 32 + (v10).take 32).zeroExtend 64) := ⟨_, hcur10, rfl⟩
  refine s_wadd .X26 .X9 .X20 hcur10 ?_
  intro d11 hcur11
  obtain ⟨v17, hcur11, hv17⟩ : ∃ v, Inv d11 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v) m st sp ∧ v = (((v0).take 32 + (v10).take 32).zeroExtend 64) := ⟨_, hcur11, rfl⟩
  refine s_wadd .X27 .X9 .X25 hcur11 ?_
  intro d12 hcur12
  obtain ⟨v18, hcur12, hv18⟩ : ∃ v, Inv d12 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v) m st sp ∧ v = (((v0).take 32 + (v14).take 32).zeroExtend 64) := ⟨_, hcur12, rfl⟩
  refine s_wsub .X28 .X9 .X19 hcur12 ?_
  intro d13 hcur13
  obtain ⟨v19, hcur13, hv19⟩ : ∃ v, Inv d13 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v) m st sp ∧ v = (((v0).take 32 - (v9).take 32).zeroExtend 64) := ⟨_, hcur13, rfl⟩
  have c_a0 : v16 = a0 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv19, sp_a0, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  have c_a1 : v17 = a1 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv19, c_a0, sp_a0, sp_a1, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  have c_a2 : v18 = a2 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv19, c_a0, c_a1, sp_a0, sp_a1, sp_a2, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  have c_a3 : v19 = a3 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv19, c_a0, c_a1, c_a2, sp_a0, sp_a1, sp_a2, sp_a3, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_wmadd .X8 .X10 .X20 .X24 hcur13 ?_
  intro d14 hcur14
  obtain ⟨v20, hcur14, hv20⟩ : ∃ v, Inv d14 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v) m st sp ∧ v = (((v1).take 32 * (v10).take 32 + v16.take 32).zeroExtend 64) := ⟨_, hcur14, rfl⟩
  refine s_weor_ror .X8 .X25 .X8 19 (by omega) hcur14 ?_
  intro d15 hcur15
  obtain ⟨v21, hcur15, hv21⟩ : ∃ v, Inv d15 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v) m st sp ∧ v = (((v14).take 32 ^^^ ((v20).take 32).rotateRight 19).zeroExtend 64) := ⟨_, hcur15, rfl⟩
  refine s_wmadd .X24 .X8 .X19 .X25 hcur15 ?_
  intro d16 hcur16
  obtain ⟨v22, hcur16, hv22⟩ : ∃ v, Inv d16 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v) m st sp ∧ v = (((v21).take 32 * (v9).take 32 + v14.take 32).zeroExtend 64) := ⟨_, hcur16, rfl⟩
  have c_b0 : v22 = b0 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv20, hv21, hv22, c_a0, c_a1, c_a2, c_a3, sp_b0, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_wmadd .X8 .X11 .X20 .X26 hcur16 ?_
  intro d17 hcur17
  obtain ⟨v23, hcur17, hv23⟩ : ∃ v, Inv d17 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v) m st sp ∧ v = (((v2).take 32 * (v10).take 32 + v17.take 32).zeroExtend 64) := ⟨_, hcur17, rfl⟩
  refine s_weor_ror .X8 .X25 .X8 19 (by omega) hcur17 ?_
  intro d18 hcur18
  obtain ⟨v24, hcur18, hv24⟩ : ∃ v, Inv d18 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v) m st sp ∧ v = (((v14).take 32 ^^^ ((v23).take 32).rotateRight 19).zeroExtend 64) := ⟨_, hcur18, rfl⟩
  refine s_wmadd .X26 .X8 .X19 .X25 hcur18 ?_
  intro d19 hcur19
  obtain ⟨v25, hcur19, hv25⟩ : ∃ v, Inv d19 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v) m st sp ∧ v = (((v24).take 32 * (v9).take 32 + v14.take 32).zeroExtend 64) := ⟨_, hcur19, rfl⟩
  have c_b1 : v25 = b1 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv23, hv24, hv25, c_a0, c_a1, c_a2, c_a3, c_b0, sp_b1, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_wmadd .X8 .X12 .X20 .X27 hcur19 ?_
  intro d20 hcur20
  obtain ⟨v26, hcur20, hv26⟩ : ∃ v, Inv d20 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v) m st sp ∧ v = (((v3).take 32 * (v10).take 32 + v18.take 32).zeroExtend 64) := ⟨_, hcur20, rfl⟩
  refine s_weor_ror .X8 .X25 .X8 19 (by omega) hcur20 ?_
  intro d21 hcur21
  obtain ⟨v27, hcur21, hv27⟩ : ∃ v, Inv d21 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v) m st sp ∧ v = (((v14).take 32 ^^^ ((v26).take 32).rotateRight 19).zeroExtend 64) := ⟨_, hcur21, rfl⟩
  refine s_wmadd .X27 .X8 .X19 .X25 hcur21 ?_
  intro d22 hcur22
  obtain ⟨v28, hcur22, hv28⟩ : ∃ v, Inv d22 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v) m st sp ∧ v = (((v27).take 32 * (v9).take 32 + v14.take 32).zeroExtend 64) := ⟨_, hcur22, rfl⟩
  have c_b2 : v28 = b2 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv26, hv27, hv28, c_a0, c_a1, c_a2, c_a3, c_b0, c_b1, sp_b2, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_wmadd .X8 .X13 .X20 .X28 hcur22 ?_
  intro d23 hcur23
  obtain ⟨v29, hcur23, hv29⟩ : ∃ v, Inv d23 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v) m st sp ∧ v = (((v4).take 32 * (v10).take 32 + v19.take 32).zeroExtend 64) := ⟨_, hcur23, rfl⟩
  refine s_weor_ror .X8 .X25 .X8 19 (by omega) hcur23 ?_
  intro d24 hcur24
  obtain ⟨v30, hcur24, hv30⟩ : ∃ v, Inv d24 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v) m st sp ∧ v = (((v14).take 32 ^^^ ((v29).take 32).rotateRight 19).zeroExtend 64) := ⟨_, hcur24, rfl⟩
  refine s_wmadd .X28 .X8 .X19 .X25 hcur24 ?_
  intro d25 hcur25
  obtain ⟨v31, hcur25, hv31⟩ : ∃ v, Inv d25 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v) m st sp ∧ v = (((v30).take 32 * (v9).take 32 + v14.take 32).zeroExtend 64) := ⟨_, hcur25, rfl⟩
  have c_b3 : v31 = b3 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv29, hv30, hv31, c_a0, c_a1, c_a2, c_a3, c_b0, c_b1, c_b2, sp_b3, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_wmadd .X8 .X14 .X20 .X24 hcur25 ?_
  intro d26 hcur26
  obtain ⟨v32, hcur26, hv32⟩ : ∃ v, Inv d26 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v) m st sp ∧ v = (((v5).take 32 * (v10).take 32 + v22.take 32).zeroExtend 64) := ⟨_, hcur26, rfl⟩
  refine s_weor_ror .X8 .X25 .X8 19 (by omega) hcur26 ?_
  intro d27 hcur27
  obtain ⟨v33, hcur27, hv33⟩ : ∃ v, Inv d27 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v) m st sp ∧ v = (((v14).take 32 ^^^ ((v32).take 32).rotateRight 19).zeroExtend 64) := ⟨_, hcur27, rfl⟩
  refine s_wmadd .X24 .X8 .X19 .X25 hcur27 ?_
  intro d28 hcur28
  obtain ⟨v34, hcur28, hv34⟩ : ∃ v, Inv d28 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v) m st sp ∧ v = (((v33).take 32 * (v9).take 32 + v14.take 32).zeroExtend 64) := ⟨_, hcur28, rfl⟩
  have c_c0 : v34 = c0 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv32, hv33, hv34, c_a0, c_a1, c_a2, c_a3, c_b0, c_b1, c_b2, c_b3, sp_c0, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_wmadd .X8 .X15 .X20 .X26 hcur28 ?_
  intro d29 hcur29
  obtain ⟨v35, hcur29, hv35⟩ : ∃ v, Inv d29 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v) m st sp ∧ v = (((v6).take 32 * (v10).take 32 + v25.take 32).zeroExtend 64) := ⟨_, hcur29, rfl⟩
  refine s_weor_ror .X8 .X25 .X8 19 (by omega) hcur29 ?_
  intro d30 hcur30
  obtain ⟨v36, hcur30, hv36⟩ : ∃ v, Inv d30 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v) m st sp ∧ v = (((v14).take 32 ^^^ ((v35).take 32).rotateRight 19).zeroExtend 64) := ⟨_, hcur30, rfl⟩
  refine s_wmadd .X26 .X8 .X19 .X25 hcur30 ?_
  intro d31 hcur31
  obtain ⟨v37, hcur31, hv37⟩ : ∃ v, Inv d31 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v) m st sp ∧ v = (((v36).take 32 * (v9).take 32 + v14.take 32).zeroExtend 64) := ⟨_, hcur31, rfl⟩
  have c_c1 : v37 = c1 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv35, hv36, hv37, c_a0, c_a1, c_a2, c_a3, c_b0, c_b1, c_b2, c_b3, c_c0, sp_c1, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_wmadd .X8 .X17 .X20 .X27 hcur31 ?_
  intro d32 hcur32
  obtain ⟨v38, hcur32, hv38⟩ : ∃ v, Inv d32 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v) m st sp ∧ v = (((v7).take 32 * (v10).take 32 + v28.take 32).zeroExtend 64) := ⟨_, hcur32, rfl⟩
  refine s_weor_ror .X8 .X25 .X8 19 (by omega) hcur32 ?_
  intro d33 hcur33
  obtain ⟨v39, hcur33, hv39⟩ : ∃ v, Inv d33 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v) m st sp ∧ v = (((v14).take 32 ^^^ ((v38).take 32).rotateRight 19).zeroExtend 64) := ⟨_, hcur33, rfl⟩
  refine s_wmadd .X27 .X8 .X19 .X25 hcur33 ?_
  intro d34 hcur34
  obtain ⟨v40, hcur34, hv40⟩ : ∃ v, Inv d34 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v) m st sp ∧ v = (((v39).take 32 * (v9).take 32 + v14.take 32).zeroExtend 64) := ⟨_, hcur34, rfl⟩
  have c_c2 : v40 = c2 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv38, hv39, hv40, c_a0, c_a1, c_a2, c_a3, c_b0, c_b1, c_b2, c_b3, c_c0, c_c1, sp_c2, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_wmadd .X8 .X18 .X20 .X28 hcur34 ?_
  intro d35 hcur35
  obtain ⟨v41, hcur35, hv41⟩ : ∃ v, Inv d35 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v) m st sp ∧ v = (((v8).take 32 * (v10).take 32 + v31.take 32).zeroExtend 64) := ⟨_, hcur35, rfl⟩
  refine s_weor_ror .X8 .X25 .X8 19 (by omega) hcur35 ?_
  intro d36 hcur36
  obtain ⟨v42, hcur36, hv42⟩ : ∃ v, Inv d36 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v) m st sp ∧ v = (((v14).take 32 ^^^ ((v41).take 32).rotateRight 19).zeroExtend 64) := ⟨_, hcur36, rfl⟩
  refine s_wmadd .X28 .X8 .X19 .X25 hcur36 ?_
  intro d37 hcur37
  obtain ⟨v43, hcur37, hv43⟩ : ∃ v, Inv d37 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v) m st sp ∧ v = (((v42).take 32 * (v9).take 32 + v14.take 32).zeroExtend 64) := ⟨_, hcur37, rfl⟩
  have c_c3 : v43 = c3 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv41, hv42, hv43, c_a0, c_a1, c_a2, c_a3, c_b0, c_b1, c_b2, c_b3, c_c0, c_c1, c_c2, sp_c3, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_weor_ror .X8 .X25 .X24 31 (by omega) hcur37 ?_
  intro d38 hcur38
  obtain ⟨v44, hcur38, hv44⟩ : ∃ v, Inv d38 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v) m st sp ∧ v = (((v14).take 32 ^^^ ((v34).take 32).rotateRight 31).zeroExtend 64) := ⟨_, hcur38, rfl⟩
  refine s_weor_ror .X7 .X25 .X26 25 (by omega) hcur38 ?_
  intro d39 hcur39
  obtain ⟨v45, hcur39, hv45⟩ : ∃ v, Inv d39 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v) m st sp ∧ v = (((v14).take 32 ^^^ ((v37).take 32).rotateRight 25).zeroExtend 64) := ⟨_, hcur39, rfl⟩
  refine s_wadd .X24 .X8 .X7 hcur39 ?_
  intro d40 hcur40
  obtain ⟨v46, hcur40, hv46⟩ : ∃ v, Inv d40 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v) m st sp ∧ v = (((v44).take 32 + (v45).take 32).zeroExtend 64) := ⟨_, hcur40, rfl⟩
  refine s_weor_ror .X8 .X25 .X27 20 (by omega) hcur40 ?_
  intro d41 hcur41
  obtain ⟨v47, hcur41, hv47⟩ : ∃ v, Inv d41 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v) m st sp ∧ v = (((v14).take 32 ^^^ ((v40).take 32).rotateRight 20).zeroExtend 64) := ⟨_, hcur41, rfl⟩
  refine s_wadd .X24 .X24 .X8 hcur41 ?_
  intro d42 hcur42
  obtain ⟨v48, hcur42, hv48⟩ : ∃ v, Inv d42 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v) m st sp ∧ v = (((v46).take 32 + (v47).take 32).zeroExtend 64) := ⟨_, hcur42, rfl⟩
  refine s_weor_ror .X8 .X25 .X28 14 (by omega) hcur42 ?_
  intro d43 hcur43
  obtain ⟨v49, hcur43, hv49⟩ : ∃ v, Inv d43 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v48) .X8 v) m st sp ∧ v = (((v14).take 32 ^^^ ((v43).take 32).rotateRight 14).zeroExtend 64) := ⟨_, hcur43, rfl⟩
  refine s_wadd .X24 .X24 .X8 hcur43 ?_
  intro d44 hcur44
  obtain ⟨v50, hcur44, hv50⟩ : ∃ v, Inv d44 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v48) .X8 v49) .X24 v) m st sp ∧ v = (((v48).take 32 + (v49).take 32).zeroExtend 64) := ⟨_, hcur44, rfl⟩
  have c_g0 : v50 = g0 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv44, hv45, hv46, hv47, hv48, hv49, hv50, c_a0, c_a1, c_a2, c_a3, c_b0, c_b1, c_b2, c_b3, c_c0, c_c1, c_c2, c_c3, sp_g0, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_movz .X8 32 (by omega) hcur44 ?_
  intro d45 hcur45
  obtain ⟨v51, hcur45, hv51⟩ : ∃ v, Inv d45 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v48) .X8 v49) .X24 v50) .X8 v) m st sp ∧ v = BitVec.ofNat 64 32 := ⟨_, hcur45, rfl⟩
  refine s_wadd .X24 .X24 .X8 hcur45 ?_
  intro d46 hcur46
  obtain ⟨v52, hcur46, hv52⟩ : ∃ v, Inv d46 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v48) .X8 v49) .X24 v50) .X8 v51) .X24 v) m st sp ∧ v = (((v50).take 32 + (v51).take 32).zeroExtend 64) := ⟨_, hcur46, rfl⟩
  have c_g1 : v52 = g1 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv51, hv52, c_a0, c_a1, c_a2, c_a3, c_b0, c_b1, c_b2, c_b3, c_c0, c_c1, c_c2, c_c3, c_g0, sp_g1, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_weor_lsr .X8 .X24 .X24 15 (by omega) hcur46 ?_
  intro d47 hcur47
  obtain ⟨v53, hcur47, hv53⟩ : ∃ v, Inv d47 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v48) .X8 v49) .X24 v50) .X8 v51) .X24 v52) .X8 v) m st sp ∧ v = (((v52).take 32 ^^^ BitVec.ushiftRight ((v52).take 32) 15).zeroExtend 64) := ⟨_, hcur47, rfl⟩
  refine s_wmadd .X24 .X8 .X20 .X25 hcur47 ?_
  intro d48 hcur48
  obtain ⟨v54, hcur48, hv54⟩ : ∃ v, Inv d48 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v48) .X8 v49) .X24 v50) .X8 v51) .X24 v52) .X8 v53) .X24 v) m st sp ∧ v = (((v53).take 32 * (v10).take 32 + v14.take 32).zeroExtend 64) := ⟨_, hcur48, rfl⟩
  have c_g2 : v54 = g2 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv53, hv54, c_a0, c_a1, c_a2, c_a3, c_b0, c_b1, c_b2, c_b3, c_c0, c_c1, c_c2, c_c3, c_g0, c_g1, sp_g2, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_weor_lsr .X8 .X24 .X24 13 (by omega) hcur48 ?_
  intro d49 hcur49
  obtain ⟨v55, hcur49, hv55⟩ : ∃ v, Inv d49 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v48) .X8 v49) .X24 v50) .X8 v51) .X24 v52) .X8 v53) .X24 v54) .X8 v) m st sp ∧ v = (((v54).take 32 ^^^ BitVec.ushiftRight ((v54).take 32) 13).zeroExtend 64) := ⟨_, hcur49, rfl⟩
  refine s_wmadd .X24 .X8 .X21 .X25 hcur49 ?_
  intro d50 hcur50
  obtain ⟨v56, hcur50, hv56⟩ : ∃ v, Inv d50 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v48) .X8 v49) .X24 v50) .X8 v51) .X24 v52) .X8 v53) .X24 v54) .X8 v55) .X24 v) m st sp ∧ v = (((v55).take 32 * (v11).take 32 + v14.take 32).zeroExtend 64) := ⟨_, hcur50, rfl⟩
  have c_g3 : v56 = g3 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv55, hv56, c_a0, c_a1, c_a2, c_a3, c_b0, c_b1, c_b2, c_b3, c_c0, c_c1, c_c2, c_c3, c_g0, c_g1, c_g2, sp_g3, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  refine s_weor_lsr .X24 .X24 .X24 16 (by omega) hcur50 ?_
  intro d51 hcur51
  obtain ⟨v57, hcur51, hv57⟩ : ∃ v, Inv d51 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v48) .X8 v49) .X24 v50) .X8 v51) .X24 v52) .X8 v53) .X24 v54) .X8 v55) .X24 v56) .X24 v) m st sp ∧ v = (((v56).take 32 ^^^ BitVec.ushiftRight ((v56).take 32) 16).zeroExtend 64) := ⟨_, hcur51, rfl⟩
  have c_dg : v57 = dg := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv57, c_a0, c_a1, c_a2, c_a3, c_b0, c_b1, c_b2, c_b3, c_c0, c_c1, c_c2, c_c3, c_g0, c_g1, c_g2, c_g3, sp_dg, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor, tkzx, tk0, tk32, ror0, add0, xor0]
  have hR16 : (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v48) .X8 v49) .X24 v50) .X8 v51) .X24 v52) .X8 v53) .X24 v54) .X8 v55) .X24 v56) .X24 v57) .X16 = h := by rw [upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _]; exact hh
  have hR22 : (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v48) .X8 v49) .X24 v50) .X8 v51) .X24 v52) .X8 v53) .X24 v54) .X8 v55) .X24 v56) .X24 v57) .X22 = v12 := by rw [upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_self]
  have hR24 : (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X8 v15) .X24 v16) .X26 v17) .X27 v18) .X28 v19) .X8 v20) .X8 v21) .X24 v22) .X8 v23) .X8 v24) .X26 v25) .X8 v26) .X8 v27) .X27 v28) .X8 v29) .X8 v30) .X28 v31) .X8 v32) .X8 v33) .X24 v34) .X8 v35) .X8 v36) .X26 v37) .X8 v38) .X8 v39) .X27 v40) .X8 v41) .X8 v42) .X28 v43) .X8 v44) .X7 v45) .X24 v46) .X8 v47) .X24 v48) .X8 v49) .X24 v50) .X8 v51) .X24 v52) .X8 v53) .X24 v54) .X8 v55) .X24 v56) .X24 v57) .X24 = v57 := upd_self _ _ _
  refine s_stp .X22 .X24 .X16 96 (by omega) hcur51 ?_ ?_ ?_
  · rw [hR16]; exact loadInt_exists_of_mapped (mapped_of_lane (j := 12) (v := pad) h12)
  · rw [hR16, hR22, hv12]; exact loadInt_exists_of_mapped (mapped_storeInt (a := h + BitVec.ofNat 64 104) (a' := h + BitVec.ofNat 64 96) (v := pad.toInt) (mapped_of_lane (j := 13) (v := out0) h13))
  intro d52 hcur52
  refine s_ret hcur52 ?_
  intro d53 hcur53
  refine cont d53 _ ⟨hcur53.regs, ?_, hcur53.status, hcur53.sp_eq⟩ ?_
  · rw [hcur53.dmem, hR16, hR22, hR24, hv12, c_dg]
    rfl
  · exact hR16

def progList : Program :=
  [.instr ⟨.W64, .LDP (rg .X9) (rg .X10) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 0), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X11) (rg .X12) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 16), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X13) (rg .X14) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 32), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X15) (rg .X17) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 48), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X18) (rg .X19) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 64), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X20) (rg .X21) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 80), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X22) (rg .X23) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, .instr ⟨.W64, .MOVZ (rg .X25) (.int64 (Int64.ofNat 0)) .LSL0⟩, .instr ⟨.W32, .ADD_s (rw .X8) (rw .X9) { reg := rw .X19, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .ADD_s (rw .X24) (rw .X8) { reg := rw .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .ADD_s (rw .X26) (rw .X9) { reg := rw .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .ADD_s (rw .X27) (rw .X9) { reg := rw .X25, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .SUB_s (rw .X28) (rw .X9) { reg := rw .X19, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X10) (rw .X20) (rw .X24)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X11) (rw .X20) (rw .X26)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X26) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X12) (rw .X20) (rw .X27)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X27) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X13) (rw .X20) (rw .X28)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X28) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X14) (rw .X20) (rw .X24)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X15) (rw .X20) (rw .X26)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X26) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X17) (rw .X20) (rw .X27)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X27) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X18) (rw .X20) (rw .X28)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X28) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X24, amount := Int64.ofNat 31, shift := .ROR }⟩, .instr ⟨.W32, .EOR_s (rw .X7) (rw .X25) { reg := rw .X26, amount := Int64.ofNat 25, shift := .ROR }⟩, .instr ⟨.W32, .ADD_s (rw .X24) (rw .X8) { reg := rw .X7, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X27, amount := Int64.ofNat 20, shift := .ROR }⟩, .instr ⟨.W32, .ADD_s (rw .X24) (rw .X24) { reg := rw .X8, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X28, amount := Int64.ofNat 14, shift := .ROR }⟩, .instr ⟨.W32, .ADD_s (rw .X24) (rw .X24) { reg := rw .X8, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MOVZ (rg .X8) (.int64 (Int64.ofNat 32)) .LSL0⟩, .instr ⟨.W32, .ADD_s (rw .X24) (rw .X24) { reg := rw .X8, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X24) { reg := rw .X24, amount := Int64.ofNat 15, shift := .LSR }⟩, .instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X20) (rw .X25)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X24) { reg := rw .X24, amount := Int64.ofNat 13, shift := .LSR }⟩, .instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X21) (rw .X25)⟩, .instr ⟨.W32, .EOR_s (rw .X24) (rw .X24) { reg := rw .X24, amount := Int64.ofNat 16, shift := .LSR }⟩, .instr ⟨.W64, .STP (rg .X22) (rg .X24) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, .instr ⟨.W64, .RET .X30⟩]

theorem layout_program_mapIdx [layout : Layout] (prog : Program) :
    (layout prog).program =
      prog.mapIdx (fun i d => (⟨d, layout.size d i⟩ :
        Kraken.Sized Directive)) := rfl

theorem addrOf_ne_layout_exists_instr [layout : Layout] {prog : Program}
    {k m j : Nat} (hkm : k ≤ m) (hmj : m < j) {i : Instr}
    (hm : prog[m]? = some (.instr i))
    (hj : (layout prog).sizeBefore j < 2 ^ 64) :
    (layout prog).addrOf k ≠ (layout prog).addrOf j := by
  letI : Labels := ⟨fun _ => 0⟩
  exact addrOf_ne_of_sizeBefore_lt
    (by have h1 := (layout prog).sizeBefore_mono hkm
        have h2 := sizeBefore_lt_of_pos hmj (layout_program_get hm)
          (layout_instr_size_pos i m)
        omega) hj


theorem size_instr [layout : Layout] (i : Instr) (k : Nat) :
    layout.size (.instr i) k = layout.instrSize k := rfl

theorem size_label [layout : Layout] (l : Label) (k : Nat) :
    layout.size (.label l) k = 0 := rfl

theorem drop_mapIdx {α β : Type} :
    ∀ (n : Nat) (f : Nat → α → β) (l : List α),
      (l.mapIdx f).drop n = (l.drop n).mapIdx (fun i => f (n + i)) := by
  intro n
  induction n with
  | zero => intro f l; simp
  | succ n ih =>
    intro f l
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.mapIdx_cons, List.drop_succ_cons, List.drop_succ_cons,
        ih (fun i => f (i + 1)) l]
      congr 1
      funext i d
      congr 1
      omega

theorem drop_mapIdx' {α β : Type} (n : Nat) (f : Nat → α → β)
    (l : List α) :
    (l.mapIdx f).drop n = (l.drop n).mapIdx (fun i => f (i + n)) := by
  rw [drop_mapIdx]
  congr 1
  funext i d
  congr 1
  omega

set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
theorem seg_all [layout : Layout] {ex : Executable}
    (hex : ex = layout progList) :
    ex.directivesFromAddress layout.start =
      ⟨.instr ⟨.W64, .LDP (rg .X9) (rg .X10) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 0), index := none } }⟩, layout.instrSize 0⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X11) (rg .X12) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 16), index := none } }⟩, layout.instrSize 1⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X13) (rg .X14) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 32), index := none } }⟩, layout.instrSize 2⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X15) (rg .X17) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 48), index := none } }⟩, layout.instrSize 3⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X18) (rg .X19) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 64), index := none } }⟩, layout.instrSize 4⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X20) (rg .X21) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 80), index := none } }⟩, layout.instrSize 5⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X22) (rg .X23) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, layout.instrSize 6⟩ ::
      ⟨.instr ⟨.W64, .MOVZ (rg .X25) (.int64 (Int64.ofNat 0)) .LSL0⟩, layout.instrSize 7⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X8) (rw .X9) { reg := rw .X19, amount := 0, shift := .LSL }⟩, layout.instrSize 8⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X24) (rw .X8) { reg := rw .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 9⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X26) (rw .X9) { reg := rw .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 10⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X27) (rw .X9) { reg := rw .X25, amount := 0, shift := .LSL }⟩, layout.instrSize 11⟩ ::
      ⟨.instr ⟨.W32, .SUB_s (rw .X28) (rw .X9) { reg := rw .X19, amount := 0, shift := .LSL }⟩, layout.instrSize 12⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X10) (rw .X20) (rw .X24)⟩, layout.instrSize 13⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, layout.instrSize 14⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X19) (rw .X25)⟩, layout.instrSize 15⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X11) (rw .X20) (rw .X26)⟩, layout.instrSize 16⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, layout.instrSize 17⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X26) (rw .X8) (rw .X19) (rw .X25)⟩, layout.instrSize 18⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X12) (rw .X20) (rw .X27)⟩, layout.instrSize 19⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, layout.instrSize 20⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X27) (rw .X8) (rw .X19) (rw .X25)⟩, layout.instrSize 21⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X13) (rw .X20) (rw .X28)⟩, layout.instrSize 22⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, layout.instrSize 23⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X28) (rw .X8) (rw .X19) (rw .X25)⟩, layout.instrSize 24⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X14) (rw .X20) (rw .X24)⟩, layout.instrSize 25⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, layout.instrSize 26⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X19) (rw .X25)⟩, layout.instrSize 27⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X15) (rw .X20) (rw .X26)⟩, layout.instrSize 28⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, layout.instrSize 29⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X26) (rw .X8) (rw .X19) (rw .X25)⟩, layout.instrSize 30⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X17) (rw .X20) (rw .X27)⟩, layout.instrSize 31⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, layout.instrSize 32⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X27) (rw .X8) (rw .X19) (rw .X25)⟩, layout.instrSize 33⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X8) (rw .X18) (rw .X20) (rw .X28)⟩, layout.instrSize 34⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, layout.instrSize 35⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X28) (rw .X8) (rw .X19) (rw .X25)⟩, layout.instrSize 36⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X24, amount := Int64.ofNat 31, shift := .ROR }⟩, layout.instrSize 37⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X7) (rw .X25) { reg := rw .X26, amount := Int64.ofNat 25, shift := .ROR }⟩, layout.instrSize 38⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X24) (rw .X8) { reg := rw .X7, amount := 0, shift := .LSL }⟩, layout.instrSize 39⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X27, amount := Int64.ofNat 20, shift := .ROR }⟩, layout.instrSize 40⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X24) (rw .X24) { reg := rw .X8, amount := 0, shift := .LSL }⟩, layout.instrSize 41⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X28, amount := Int64.ofNat 14, shift := .ROR }⟩, layout.instrSize 42⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X24) (rw .X24) { reg := rw .X8, amount := 0, shift := .LSL }⟩, layout.instrSize 43⟩ ::
      ⟨.instr ⟨.W64, .MOVZ (rg .X8) (.int64 (Int64.ofNat 32)) .LSL0⟩, layout.instrSize 44⟩ ::
      ⟨.instr ⟨.W32, .ADD_s (rw .X24) (rw .X24) { reg := rw .X8, amount := 0, shift := .LSL }⟩, layout.instrSize 45⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X24) { reg := rw .X24, amount := Int64.ofNat 15, shift := .LSR }⟩, layout.instrSize 46⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X20) (rw .X25)⟩, layout.instrSize 47⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X8) (rw .X24) { reg := rw .X24, amount := Int64.ofNat 13, shift := .LSR }⟩, layout.instrSize 48⟩ ::
      ⟨.instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X21) (rw .X25)⟩, layout.instrSize 49⟩ ::
      ⟨.instr ⟨.W32, .EOR_s (rw .X24) (rw .X24) { reg := rw .X24, amount := Int64.ofNat 16, shift := .LSR }⟩, layout.instrSize 50⟩ ::
      ⟨.instr ⟨.W64, .STP (rg .X22) (rg .X24) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, layout.instrSize 51⟩ ::
      ⟨.instr ⟨.W64, .RET .X30⟩, layout.instrSize 52⟩ ::
      (layout progList).program.drop 53 := by
  letI := ex.labels
  have hstart : layout.start = ex.addrOf 0 := by
    rw [hex]; exact (layout progList).addrOf_zero.symm
  have hsplit : progList = [.instr ⟨.W64, .LDP (rg .X9) (rg .X10) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 0), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X11) (rg .X12) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 16), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X13) (rg .X14) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 32), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X15) (rg .X17) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 48), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X18) (rg .X19) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 64), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X20) (rg .X21) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 80), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X22) (rg .X23) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, .instr ⟨.W64, .MOVZ (rg .X25) (.int64 (Int64.ofNat 0)) .LSL0⟩, .instr ⟨.W32, .ADD_s (rw .X8) (rw .X9) { reg := rw .X19, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .ADD_s (rw .X24) (rw .X8) { reg := rw .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .ADD_s (rw .X26) (rw .X9) { reg := rw .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .ADD_s (rw .X27) (rw .X9) { reg := rw .X25, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .SUB_s (rw .X28) (rw .X9) { reg := rw .X19, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X10) (rw .X20) (rw .X24)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X11) (rw .X20) (rw .X26)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X26) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X12) (rw .X20) (rw .X27)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X27) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X13) (rw .X20) (rw .X28)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X28) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X14) (rw .X20) (rw .X24)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X15) (rw .X20) (rw .X26)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X26) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X17) (rw .X20) (rw .X27)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X27) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .MADD (rw .X8) (rw .X18) (rw .X20) (rw .X28)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X8, amount := Int64.ofNat 19, shift := .ROR }⟩, .instr ⟨.W32, .MADD (rw .X28) (rw .X8) (rw .X19) (rw .X25)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X24, amount := Int64.ofNat 31, shift := .ROR }⟩, .instr ⟨.W32, .EOR_s (rw .X7) (rw .X25) { reg := rw .X26, amount := Int64.ofNat 25, shift := .ROR }⟩, .instr ⟨.W32, .ADD_s (rw .X24) (rw .X8) { reg := rw .X7, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X27, amount := Int64.ofNat 20, shift := .ROR }⟩, .instr ⟨.W32, .ADD_s (rw .X24) (rw .X24) { reg := rw .X8, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X25) { reg := rw .X28, amount := Int64.ofNat 14, shift := .ROR }⟩, .instr ⟨.W32, .ADD_s (rw .X24) (rw .X24) { reg := rw .X8, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MOVZ (rg .X8) (.int64 (Int64.ofNat 32)) .LSL0⟩, .instr ⟨.W32, .ADD_s (rw .X24) (rw .X24) { reg := rw .X8, amount := 0, shift := .LSL }⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X24) { reg := rw .X24, amount := Int64.ofNat 15, shift := .LSR }⟩, .instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X20) (rw .X25)⟩, .instr ⟨.W32, .EOR_s (rw .X8) (rw .X24) { reg := rw .X24, amount := Int64.ofNat 13, shift := .LSR }⟩, .instr ⟨.W32, .MADD (rw .X24) (rw .X8) (rw .X21) (rw .X25)⟩, .instr ⟨.W32, .EOR_s (rw .X24) (rw .X24) { reg := rw .X24, amount := Int64.ofNat 16, shift := .LSR }⟩, .instr ⟨.W64, .STP (rg .X22) (rg .X24) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, .instr ⟨.W64, .RET .X30⟩] ++ progList.drop 53 := rfl
  rw [hstart, directivesFrom_addrOf
    (fun k hk => absurd hk (Nat.not_lt_zero k))]
  rw [layout_program_mapIdx, drop_mapIdx']
  generalize hds : (progList.drop 53).mapIdx (fun i d =>
      (⟨d, layout.size d (i + 53)⟩ : Kraken.Sized Directive)) = ds
  rw [hex, layout_program_mapIdx, hsplit, List.mapIdx_append]
  simp only [List.length_cons, List.length_nil]
  simp only [List.mapIdx_cons, List.mapIdx_nil, size_instr, List.drop_zero,
    Nat.reduceAdd]
  rw [← hds]
  rfl

set_option linter.all false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in




theorem result
    (c : Directive → Program → Program)
    (hc : ∀ x xs, c x xs = x :: xs)
    (rg64 : XReg → RegOrZr .W64)
    (hrg : ∀ a, rg64 a = .low (.reg a) .W64)
    (sh : XReg → ShiftRegExpr .W64)
    (hsh : ∀ a, sh a = { reg := rg64 a, amount := 0, shift := .LSL })
    (di : Operation .W64 → Directive)
    (hdi : ∀ op, di op = .instr ⟨.W64, op⟩)
    (eq : BitVec 64 → BitVec 64 → Prop)
    (heq : ∀ a b, eq a b = (a = b))
    (xb ad mu hi an : BitVec 64 → BitVec 64 → BitVec 64)
    (hxb : ∀ a b, xb a b = BitVec.xor a b)
    (had : ∀ a b, ad a b = a + b)
    (hmu : ∀ a b, mu a b = BitVec.mul a b)
    (hhi : ∀ a b, hi a b = (BitVec.ofInt
      (RegWidth.W64.bits + RegWidth.W64.bits)
      (a.unsigned * b.unsigned)).extractLsb'
      RegWidth.W64.bits RegWidth.W64.bits)
    (han : ∀ a b, an a b = BitVec.and a b)
    (sl sr : BitVec 64 → Nat → BitVec 64)
    (hsl : ∀ a n, sl a n = a <<< n)
    (hsr : ∀ a n, sr a n = BitVec.ushiftRight a n)
    (tk : BitVec 64 → BitVec 32)
    (htk : ∀ a, tk a = a.take 32)
    (zx : BitVec 32 → BitVec 64)
    (hzx : ∀ a, zx a = a.zeroExtend 64)
    (ad32 sb32 mu32 xr32 : BitVec 32 → BitVec 32 → BitVec 32)
    (had32 : ∀ a b, ad32 a b = a + b)
    (hsb32 : ∀ a b, sb32 a b = a - b)
    (hmu32 : ∀ a b, mu32 a b = BitVec.mul a b)
    (hxr32 : ∀ a b, xr32 a b = BitVec.xor a b)
    (rr32 sr32 : BitVec 32 → Nat → BitVec 32)
    (hrr32 : ∀ a n, rr32 a n = a.rotateRight n)
    (hsr32 : ∀ a n, sr32 a n = BitVec.ushiftRight a n)
    (e3 a3 d3 : XReg → XReg → XReg → Directive)
    (he3 : ∀ a b d, e3 a b d = di (.EOR_s (rg64 a) (rg64 b) (sh d)))
    (ha3 : ∀ a b d, a3 a b d = di (.ADD_s (rg64 a) (rg64 b) (sh d)))
    (hd3 : ∀ a b d, d3 a b d = di (.AND_s (rg64 a) (rg64 b) (sh d)))
    (xl xr : XReg → XReg → XReg → Nat → Directive)
    (hxl : ∀ a b d n, xl a b d n = di (.EOR_s (rg64 a) (rg64 b)
      { reg := rg64 d, amount := Int64.ofNat n, shift := .LSL }))
    (hxr : ∀ a b d n, xr a b d n = di (.EOR_s (rg64 a) (rg64 b)
      { reg := rg64 d, amount := Int64.ofNat n, shift := .LSR }))
    (um : XReg → XReg → XReg → Directive)
    (hum : ∀ a b d, um a b d = di (.UMULH (rg64 a) (rg64 b) (rg64 d)))
    (md : XReg → XReg → XReg → XReg → Directive)
    (hmd : ∀ a b d e, md a b d e = di (.MADD (rg64 a) (rg64 b) (rg64 d) (rg64 e)))
    (p q : Nat → XReg → XReg → XReg → Directive)
    (hp : ∀ n a b o, p n a b o = di (.LDP (rg64 a) (rg64 b)
      { base := o, off := .imm { imm := .int64 (Int64.ofNat n), index := none } }))
    (hq : ∀ n a b o, q n a b o = di (.STP (rg64 a) (rg64 b)
      { base := o, off := .imm { imm := .int64 (Int64.ofNat n), index := none } }))
    (rg32 : XReg → RegOrZr .W32)
    (hrg32 : ∀ a, rg32 a = .low (.reg a) .W32)
    (sh32 : XReg → ShiftRegExpr .W32)
    (hsh32 : ∀ a, sh32 a = { reg := rg32 a, amount := 0, shift := .LSL })
    (di32 : Operation .W32 → Directive)
    (hdi32 : ∀ op, di32 op = .instr ⟨.W32, op⟩)
    (wa ws : XReg → XReg → XReg → Directive)
    (hwa : ∀ a b d, wa a b d = di32 (.ADD_s (rg32 a) (rg32 b) (sh32 d)))
    (hws : ∀ a b d, ws a b d = di32 (.SUB_s (rg32 a) (rg32 b) (sh32 d)))
    (wm : XReg → XReg → XReg → XReg → Directive)
    (hwm : ∀ a b d e, wm a b d e = di32 (.MADD (rg32 a) (rg32 b) (rg32 d) (rg32 e)))
    (wxr wxs : XReg → XReg → XReg → Nat → Directive)
    (hwxr : ∀ a b d n, wxr a b d n = di32 (.EOR_s (rg32 a) (rg32 b)
      { reg := rg32 d, amount := Int64.ofNat n, shift := .ROR }))
    (hwxs : ∀ a b d n, wxs a b d n = di32 (.EOR_s (rg32 a) (rg32 b)
      { reg := rg32 d, amount := Int64.ofNat n, shift := .LSR }))
    (mz : XReg → Nat → Directive)
    (hmz : ∀ a n, mz a n = di (.MOVZ (rg64 a)
      (.int64 (Int64.ofNat n)) .LSL0))
    (rt : Directive)
    (hrt : rt = .instr ⟨.W64, .RET .X30⟩)
    (g : XReg → Reg64s → BitVec 64)
    (hg : ∀ a s, g a s = s.getRegOrZr (rg64 a))
    (laneAt : MachineData → BitVec 64 → Nat → BitVec 64 → Prop)
    (hlaneAt : ∀ d h i v, laneAt d h i v =
      (Mem.loadBytes d.dmem (h + BitVec.ofNat 64 (8 * i)) 8 =
        some (Int.toBytes 8 v.toNat)))
    (prog : Program)
    (hprog : prog = (c (p 0 .X9 .X10 .X16) (c (p 16 .X11 .X12 .X16) (c (p 32 .X13 .X14 .X16) (c (p 48 .X15 .X17 .X16) (c (p 64 .X18 .X19 .X16) (c (p 80 .X20 .X21 .X16) (c (p 96 .X22 .X23 .X16) (c (mz .X25 0) (c (wa .X8 .X9 .X19) (c (wa .X24 .X8 .X20) (c (wa .X26 .X9 .X20) (c (wa .X27 .X9 .X25) (c (ws .X28 .X9 .X19) (c (wm .X8 .X10 .X20 .X24) (c (wxr .X8 .X25 .X8 19) (c (wm .X24 .X8 .X19 .X25) (c (wm .X8 .X11 .X20 .X26) (c (wxr .X8 .X25 .X8 19) (c (wm .X26 .X8 .X19 .X25) (c (wm .X8 .X12 .X20 .X27) (c (wxr .X8 .X25 .X8 19) (c (wm .X27 .X8 .X19 .X25) (c (wm .X8 .X13 .X20 .X28) (c (wxr .X8 .X25 .X8 19) (c (wm .X28 .X8 .X19 .X25) (c (wm .X8 .X14 .X20 .X24) (c (wxr .X8 .X25 .X8 19) (c (wm .X24 .X8 .X19 .X25) (c (wm .X8 .X15 .X20 .X26) (c (wxr .X8 .X25 .X8 19) (c (wm .X26 .X8 .X19 .X25) (c (wm .X8 .X17 .X20 .X27) (c (wxr .X8 .X25 .X8 19) (c (wm .X27 .X8 .X19 .X25) (c (wm .X8 .X18 .X20 .X28) (c (wxr .X8 .X25 .X8 19) (c (wm .X28 .X8 .X19 .X25) (c (wxr .X8 .X25 .X24 31) (c (wxr .X7 .X25 .X26 25) (c (wa .X24 .X8 .X7) (c (wxr .X8 .X25 .X27 20) (c (wa .X24 .X24 .X8) (c (wxr .X8 .X25 .X28 14) (c (wa .X24 .X24 .X8) (c (mz .X8 32) (c (wa .X24 .X24 .X8) (c (wxs .X8 .X24 .X24 15) (c (wm .X24 .X8 .X20 .X25) (c (wxs .X8 .X24 .X24 13) (c (wm .X24 .X8 .X21 .X25) (c (wxs .X24 .X24 .X24 16) (c (q 96 .X22 .X24 .X16) (c rt ([])))))))))))))))))))))))))))))))))))))))))))))))))))))))
    [layout : Layout] (ex : Executable) (hex : ex = layout prog)
    (hsize : Nat.lt (ex.sizeBefore 53) (Nat.pow 2 64))
    (d : MachineData)
    (h ra seed l0 l1 l2 l3 l4 l5 l6 l7 p1 p2 p3 pad out0 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 g0 g1 g2 g3 dg : BitVec 64)
    (hh : g .X16 d.regs = h)
    (hra : g .X30 d.regs = ra)
    (hinit : laneAt d h 0 seed ∧ laneAt d h 1 l0 ∧ laneAt d h 2 l1 ∧ laneAt d h 3 l2 ∧ laneAt d h 4 l3 ∧ laneAt d h 5 l4 ∧ laneAt d h 6 l5 ∧ laneAt d h 7 l6 ∧ laneAt d h 8 l7 ∧ laneAt d h 9 p1 ∧ laneAt d h 10 p2 ∧ laneAt d h 11 p3 ∧ laneAt d h 12 pad ∧ laneAt d h 13 out0 ∧ eq p1 (BitVec.ofNat 64 0x9E3779B1) ∧ eq p2 (BitVec.ofNat 64 0x85EBCA77) ∧ eq p3 (BitVec.ofNat 64 0xC2B2AE3D))
    (hspec : eq a0 (zx (ad32 (ad32 (tk seed) (tk p1)) (tk p2))) ∧ eq a1 (zx (ad32 (tk seed) (tk p2))) ∧ eq a2 (zx (tk seed)) ∧ eq a3 (zx (sb32 (tk seed) (tk p1))) ∧ eq b0 (zx (mu32 (rr32 (ad32 (mu32 (tk l0) (tk p2)) (tk a0)) 19) (tk p1))) ∧ eq b1 (zx (mu32 (rr32 (ad32 (mu32 (tk l1) (tk p2)) (tk a1)) 19) (tk p1))) ∧ eq b2 (zx (mu32 (rr32 (ad32 (mu32 (tk l2) (tk p2)) (tk a2)) 19) (tk p1))) ∧ eq b3 (zx (mu32 (rr32 (ad32 (mu32 (tk l3) (tk p2)) (tk a3)) 19) (tk p1))) ∧ eq c0 (zx (mu32 (rr32 (ad32 (mu32 (tk l4) (tk p2)) (tk b0)) 19) (tk p1))) ∧ eq c1 (zx (mu32 (rr32 (ad32 (mu32 (tk l5) (tk p2)) (tk b1)) 19) (tk p1))) ∧ eq c2 (zx (mu32 (rr32 (ad32 (mu32 (tk l6) (tk p2)) (tk b2)) 19) (tk p1))) ∧ eq c3 (zx (mu32 (rr32 (ad32 (mu32 (tk l7) (tk p2)) (tk b3)) 19) (tk p1))) ∧ eq g0 (zx (ad32 (ad32 (ad32 (rr32 (tk c0) 31) (rr32 (tk c1) 25)) (rr32 (tk c2) 20)) (rr32 (tk c3) 14))) ∧ eq g1 (zx (ad32 (tk g0) 32)) ∧ eq g2 (zx (mu32 (xr32 (tk g1) (sr32 (tk g1) 15)) (tk p2))) ∧ eq g3 (zx (mu32 (xr32 (tk g2) (sr32 (tk g2) 13)) (tk p3))) ∧ eq dg (zx (xr32 (tk g3) (sr32 (tk g3) 16)))) :
    Eventually (straightlineStep ex)
      (fun s => s.pc = Int64.ofInt ra.signed ∧
        laneAt s.data h 0 seed ∧ laneAt s.data h 1 l0 ∧ laneAt s.data h 2 l1 ∧ laneAt s.data h 3 l2 ∧ laneAt s.data h 4 l3 ∧ laneAt s.data h 5 l4 ∧ laneAt s.data h 6 l5 ∧ laneAt s.data h 7 l6 ∧ laneAt s.data h 8 l7 ∧ laneAt s.data h 9 p1 ∧ laneAt s.data h 10 p2 ∧ laneAt s.data h 11 p3 ∧ laneAt s.data h 12 pad ∧ laneAt s.data h 13 dg ∧
        (∀ a, Nat.le 112 (BitVec.sub a h).toNat →
          Mem.loadBytes s.data.dmem a 1 = Mem.loadBytes d.dmem a 1) ∧
        g .X16 s.data.regs = h)
      ⟨d, layout.start⟩ := by
  have hprogList : prog = progList := by
    rw [hprog]
    simp only [hc, hp, hq, he3, ha3, hd3, hxl, hxr, hum, hmd, hmz,
      hwa, hws, hwm, hwxr, hwxs, hrt, hrg, hsh, hdi, hrg32, hsh32, hdi32]
    rfl
  have hex' : ex = layout progList := by rw [hex, hprogList]
  rw [hg] at hh hra
  have hi0 := hinit.1
  have hi1 := hinit.2.1
  have hi2 := hinit.2.2.1
  have hi3 := hinit.2.2.2.1
  have hi4 := hinit.2.2.2.2.1
  have hi5 := hinit.2.2.2.2.2.1
  have hi6 := hinit.2.2.2.2.2.2.1
  have hi7 := hinit.2.2.2.2.2.2.2.1
  have hi8 := hinit.2.2.2.2.2.2.2.2.1
  have hi9 := hinit.2.2.2.2.2.2.2.2.2.1
  have hi10 := hinit.2.2.2.2.2.2.2.2.2.2.1
  have hi11 := hinit.2.2.2.2.2.2.2.2.2.2.2.1
  have hi12 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi13 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi14 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi15 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi16 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have sp0 := hspec.1
  have sp1 := hspec.2.1
  have sp2 := hspec.2.2.1
  have sp3 := hspec.2.2.2.1
  have sp4 := hspec.2.2.2.2.1
  have sp5 := hspec.2.2.2.2.2.1
  have sp6 := hspec.2.2.2.2.2.2.1
  have sp7 := hspec.2.2.2.2.2.2.2.1
  have sp8 := hspec.2.2.2.2.2.2.2.2.1
  have sp9 := hspec.2.2.2.2.2.2.2.2.2.1
  have sp10 := hspec.2.2.2.2.2.2.2.2.2.2.1
  have sp11 := hspec.2.2.2.2.2.2.2.2.2.2.2.1
  have sp12 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp13 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp14 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp15 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp16 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hlaneAt] at hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7 hi8 hi9 hi10 hi11 hi12 hi13
  simp only [heq] at hi14 hi15 hi16
  simp only [heq, hxb, had, hmu, hhi, han, hsl, hsr, htk, hzx, had32, hsb32, hmu32, hxr32, hrr32, hsr32] at sp0 sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12 sp13 sp14 sp15 sp16
  have hh' : gv .X16 d = h := by
    show d.regs.getRegOrZr (rg .X16) = h
    rw [show rg .X16 = rg64 .X16 from (hrg .X16).symm]
    exact hh
  have hra' : gv .X30 d = ra := by
    show d.regs.getRegOrZr (rg .X30) = ra
    rw [show rg .X30 = rg64 .X30 from (hrg .X30).symm]
    exact hra
  letI := ex.labels
  refine ev_run (seg_all hex') ?_
  refine main_run (ds := (layout progList).program.drop 53)
    (pc := layout.start) (r := fun a => gv a d)
    (m := d.dmem) (st := d.status) (sp := d.regs.SP)
    layout.instrSize hh'
    hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7 hi8 hi9 hi10 hi11 hi12 hi13
    sp0 sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12 sp13 sp14 sp15 sp16
    ⟨fun a => rfl, rfl, rfl, rfl⟩ ?_
  intro d' r' hInv hr16
  show Eventually (straightlineStep ex) _
    ⟨d', Int64.ofInt (gv .X30 d).signed⟩
  rw [hra']
  refine Eventually.done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi0
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi1
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi2
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi3
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi4
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi5
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi6
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi7
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi8
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi9
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi10
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi11
  · rw [hlaneAt, hInv.dmem]; exact fin_lane12
  · rw [hlaneAt, hInv.dmem]; exact fin_lane13
  · intro a ha; rw [hInv.dmem]; exact fin_frame ha
  · rw [hg, hrg]
    have hr := hInv.regs .X16
    rw [hr16] at hr
    exact hr

#print axioms result

end Contribution
