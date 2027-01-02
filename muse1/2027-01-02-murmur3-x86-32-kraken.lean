import Kraken.AArch64.OmniSemantics
/-!
# Kraken AArch64: straight-line MurmurHash3 x86_32 exactly-32-byte routine
Slug kraken-aarch64-murmurhash3-x86-32-32byte-correct. Exactly 32
bytes, no tail: eight little-endian u32 words w0..w7 extracted from
four little-endian u64 window lanes l0..l3, 32-bit seed lane masked
to 32 bits (seed universally quantified), single 32-bit state h.
Per word (all arithmetic wrapping u32): k = rotl15(w * 0xcc9e2d51)
* 0x1b873593; h = rotl13(h ^ k) * 5 + 0xe6546b64. Finalisation:
h ^= 32, then fmix32: h ^= h >> 16; h *= 0x85ebca6b; h ^= h >> 13;
h *= 0xc2b2ae35; h ^= h >> 16 (logical shifts). Digest (32-bit,
zero-extended in the 64-bit lane) stored in the window output lane,
framing outside the 112-byte window. Constant lanes c1, c2, c3, f1,
f2, mask m32 and packed pk = 5 + (32 << 32) are window inputs pinned
by hypothesis in the root statement. Rotations are computed
unmasked in 64-bit registers and masked after the following
multiply/add, so every low-32 result equals the u32 equation above.
Equation-diff (rule 12): credited #6768 MurmurHash3 x64_128
exactly-32B and #6762 x64_128 16B have a 128-bit two-lane state,
64-bit constants, rotl31/27/33 rounds, fmix64 finalisation and
128-bit output; this routine is the single-32-bit-state x86_32
equation above with rotl15/13 rounds and fmix32, a different
equation, not a constant swap or companion. Rejected #5382
MurmurHash3 fmix64 exact frontier is disclosed; this claim is the
full 32-byte routine equation, not a frontier/bijection claim.
Census: credited records checked 2027-01-02, queries MurmurHash3
x86 / x86_32 / fmix32 / 0xcc9e2d51 all zero records; same-day
re-census at packaging is still owed, overlap = STOP, and no
clearance beyond that census is claimed here. Vectors (seed 0):
zero32 0x1850d298, bytes 0..31 0xcac37638, ff32 0x62174b8d;
zero32 seed 1: 0x0b96983e. Structural model (rule 12): komihash
#6835 / foldhash scaffold shape, Kraken pin
6930e39c710ac5e5307612e985f97520858023ab, leanVM pin
ce9d18fe2679781bd3e575182234dc4372b176ea, Lean 4.36.0; template
structure only, every identity field written fresh, attribution
and wallet fields intentionally absent for Claude to insert.
Zero dependency (rule 13).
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



/-- `eor dst, a, b LSL k` (k < 64): dst := r a ^^^ (r b <<< k). New
for SuperFastHash shifts, analog s_eor_lsr. -/
theorem s_eor_lsl (dst a b : XReg) (k' : Nat) (hk : k' < 64)
    (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (r a ^^^ (r b <<< k'))) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W64, .EOR_s (rg dst) (rg a)
      { reg := rg b, amount := Int64.ofNat k', shift := .LSL }⟩, sz⟩ :: ds)
      d pc ret post := by
  simp only [run, Directives.interp, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, ShiftRegExpr.interp, MachineData.setRegOrZr]
  have ha : d.regs.getRegOrZr (rg a) = r a := h.regs a
  have hb : d.regs.getRegOrZr (rg b) = r b := h.regs b
  rw [ha, hb, amount_ofNat_lt64 k' hk]
  exact k _ (inv_set h dst _)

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
/-- Whole 112-directive routine. -/
theorem main_run [Labels]
    {h l0 l1 l2 l3 seed c1 c2 c3 f1 f2 m32 pk pad out0 q0 ct fv w0 a0 b0 k0 d0 e0 g0 q1 w1 a1 b1 k1 d1 e1 g1 q2 w2 a2 b2 k2 d2 e2 g2 q3 w3 a3 b3 k3 d3 e3 g3 q4 w4 a4 b4 k4 d4 e4 g4 q5 w5 a5 b5 k5 d5 e5 g5 q6 w6 a6 b6 k6 d6 e6 g6 q7 w7 a7 b7 k7 d7 e7 g7 q8 r0 r1 r2 r3 r4 dg : BitVec 64}
    (szs : Nat → Nat)
    (hh : r .X16 = h)
    (h0 : Mem.loadBytes m (h + BitVec.ofNat 64 0) 8 =
      some (Int.toBytes 8 l0.toNat))
    (h1 : Mem.loadBytes m (h + BitVec.ofNat 64 8) 8 =
      some (Int.toBytes 8 l1.toNat))
    (h2 : Mem.loadBytes m (h + BitVec.ofNat 64 16) 8 =
      some (Int.toBytes 8 l2.toNat))
    (h3 : Mem.loadBytes m (h + BitVec.ofNat 64 24) 8 =
      some (Int.toBytes 8 l3.toNat))
    (h4 : Mem.loadBytes m (h + BitVec.ofNat 64 32) 8 =
      some (Int.toBytes 8 seed.toNat))
    (h5 : Mem.loadBytes m (h + BitVec.ofNat 64 40) 8 =
      some (Int.toBytes 8 c1.toNat))
    (h6 : Mem.loadBytes m (h + BitVec.ofNat 64 48) 8 =
      some (Int.toBytes 8 c2.toNat))
    (h7 : Mem.loadBytes m (h + BitVec.ofNat 64 56) 8 =
      some (Int.toBytes 8 c3.toNat))
    (h8 : Mem.loadBytes m (h + BitVec.ofNat 64 64) 8 =
      some (Int.toBytes 8 f1.toNat))
    (h9 : Mem.loadBytes m (h + BitVec.ofNat 64 72) 8 =
      some (Int.toBytes 8 f2.toNat))
    (h10 : Mem.loadBytes m (h + BitVec.ofNat 64 80) 8 =
      some (Int.toBytes 8 m32.toNat))
    (h11 : Mem.loadBytes m (h + BitVec.ofNat 64 88) 8 =
      some (Int.toBytes 8 pk.toNat))
    (h12 : Mem.loadBytes m (h + BitVec.ofNat 64 96) 8 =
      some (Int.toBytes 8 pad.toNat))
    (h13 : Mem.loadBytes m (h + BitVec.ofNat 64 104) 8 =
      some (Int.toBytes 8 out0.toNat))
    (sp_q0 : q0 = seed &&& m32)
    (sp_ct : ct = BitVec.ushiftRight pk 32)
    (sp_fv : fv = pk &&& m32)
    (sp_w0 : w0 = l0 &&& m32)
    (sp_a0 : a0 = w0 * c1)
    (sp_b0 : b0 = (BitVec.ushiftRight a0 17) ^^^ (a0 <<< 15))
    (sp_k0 : k0 = (b0 * c2) &&& m32)
    (sp_d0 : d0 = q0 ^^^ k0)
    (sp_e0 : e0 = (BitVec.ushiftRight d0 19) ^^^ (d0 <<< 13))
    (sp_g0 : g0 = (e0 * fv) + c3)
    (sp_q1 : q1 = g0 &&& m32)
    (sp_w1 : w1 = BitVec.ushiftRight l0 32)
    (sp_a1 : a1 = w1 * c1)
    (sp_b1 : b1 = (BitVec.ushiftRight a1 17) ^^^ (a1 <<< 15))
    (sp_k1 : k1 = (b1 * c2) &&& m32)
    (sp_d1 : d1 = q1 ^^^ k1)
    (sp_e1 : e1 = (BitVec.ushiftRight d1 19) ^^^ (d1 <<< 13))
    (sp_g1 : g1 = (e1 * fv) + c3)
    (sp_q2 : q2 = g1 &&& m32)
    (sp_w2 : w2 = l1 &&& m32)
    (sp_a2 : a2 = w2 * c1)
    (sp_b2 : b2 = (BitVec.ushiftRight a2 17) ^^^ (a2 <<< 15))
    (sp_k2 : k2 = (b2 * c2) &&& m32)
    (sp_d2 : d2 = q2 ^^^ k2)
    (sp_e2 : e2 = (BitVec.ushiftRight d2 19) ^^^ (d2 <<< 13))
    (sp_g2 : g2 = (e2 * fv) + c3)
    (sp_q3 : q3 = g2 &&& m32)
    (sp_w3 : w3 = BitVec.ushiftRight l1 32)
    (sp_a3 : a3 = w3 * c1)
    (sp_b3 : b3 = (BitVec.ushiftRight a3 17) ^^^ (a3 <<< 15))
    (sp_k3 : k3 = (b3 * c2) &&& m32)
    (sp_d3 : d3 = q3 ^^^ k3)
    (sp_e3 : e3 = (BitVec.ushiftRight d3 19) ^^^ (d3 <<< 13))
    (sp_g3 : g3 = (e3 * fv) + c3)
    (sp_q4 : q4 = g3 &&& m32)
    (sp_w4 : w4 = l2 &&& m32)
    (sp_a4 : a4 = w4 * c1)
    (sp_b4 : b4 = (BitVec.ushiftRight a4 17) ^^^ (a4 <<< 15))
    (sp_k4 : k4 = (b4 * c2) &&& m32)
    (sp_d4 : d4 = q4 ^^^ k4)
    (sp_e4 : e4 = (BitVec.ushiftRight d4 19) ^^^ (d4 <<< 13))
    (sp_g4 : g4 = (e4 * fv) + c3)
    (sp_q5 : q5 = g4 &&& m32)
    (sp_w5 : w5 = BitVec.ushiftRight l2 32)
    (sp_a5 : a5 = w5 * c1)
    (sp_b5 : b5 = (BitVec.ushiftRight a5 17) ^^^ (a5 <<< 15))
    (sp_k5 : k5 = (b5 * c2) &&& m32)
    (sp_d5 : d5 = q5 ^^^ k5)
    (sp_e5 : e5 = (BitVec.ushiftRight d5 19) ^^^ (d5 <<< 13))
    (sp_g5 : g5 = (e5 * fv) + c3)
    (sp_q6 : q6 = g5 &&& m32)
    (sp_w6 : w6 = l3 &&& m32)
    (sp_a6 : a6 = w6 * c1)
    (sp_b6 : b6 = (BitVec.ushiftRight a6 17) ^^^ (a6 <<< 15))
    (sp_k6 : k6 = (b6 * c2) &&& m32)
    (sp_d6 : d6 = q6 ^^^ k6)
    (sp_e6 : e6 = (BitVec.ushiftRight d6 19) ^^^ (d6 <<< 13))
    (sp_g6 : g6 = (e6 * fv) + c3)
    (sp_q7 : q7 = g6 &&& m32)
    (sp_w7 : w7 = BitVec.ushiftRight l3 32)
    (sp_a7 : a7 = w7 * c1)
    (sp_b7 : b7 = (BitVec.ushiftRight a7 17) ^^^ (a7 <<< 15))
    (sp_k7 : k7 = (b7 * c2) &&& m32)
    (sp_d7 : d7 = q7 ^^^ k7)
    (sp_e7 : e7 = (BitVec.ushiftRight d7 19) ^^^ (d7 <<< 13))
    (sp_g7 : g7 = (e7 * fv) + c3)
    (sp_q8 : q8 = g7 &&& m32)
    (sp_r0 : r0 = q8 ^^^ ct)
    (sp_r1 : r1 = r0 ^^^ BitVec.ushiftRight r0 16)
    (sp_r2 : r2 = (r1 * f1) &&& m32)
    (sp_r3 : r3 = r2 ^^^ BitVec.ushiftRight r2 13)
    (sp_r4 : r4 = (r3 * f2) &&& m32)
    (sp_dg : dg = r4 ^^^ BitVec.ushiftRight r4 16)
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
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X13) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 8⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X28) (rg .X25) { reg := rg .X21, amount := Int64.ofNat 32, shift := .LSR }⟩, szs 9⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X21) (rg .X21) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 10⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X9) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 11⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, szs 12⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, szs 13⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, szs 14⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, szs 15⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 16⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, szs 17⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, szs 18⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, szs 19⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, szs 20⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 21⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X9, amount := Int64.ofNat 32, shift := .LSR }⟩, szs 22⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, szs 23⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, szs 24⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, szs 25⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, szs 26⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 27⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, szs 28⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, szs 29⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, szs 30⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, szs 31⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 32⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X10) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 33⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, szs 34⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, szs 35⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, szs 36⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, szs 37⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 38⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, szs 39⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, szs 40⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, szs 41⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, szs 42⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 43⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X10, amount := Int64.ofNat 32, shift := .LSR }⟩, szs 44⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, szs 45⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, szs 46⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, szs 47⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, szs 48⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 49⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, szs 50⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, szs 51⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, szs 52⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, szs 53⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 54⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X11) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 55⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, szs 56⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, szs 57⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, szs 58⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, szs 59⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 60⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, szs 61⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, szs 62⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, szs 63⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, szs 64⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 65⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X11, amount := Int64.ofNat 32, shift := .LSR }⟩, szs 66⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, szs 67⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, szs 68⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, szs 69⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, szs 70⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 71⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, szs 72⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, szs 73⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, szs 74⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, szs 75⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 76⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X12) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 77⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, szs 78⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, szs 79⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, szs 80⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, szs 81⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 82⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, szs 83⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, szs 84⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, szs 85⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, szs 86⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 87⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X12, amount := Int64.ofNat 32, shift := .LSR }⟩, szs 88⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, szs 89⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, szs 90⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, szs 91⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, szs 92⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 93⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, szs 94⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, szs 95⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, szs 96⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, szs 97⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 98⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X28, amount := 0, shift := .LSL }⟩, szs 99⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 16, shift := .LSR }⟩, szs 100⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, szs 101⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X18) (rg .X25)⟩, szs 102⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 103⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSR }⟩, szs 104⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, szs 105⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X19) (rg .X25)⟩, szs 106⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, szs 107⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 16, shift := .LSR }⟩, szs 108⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, szs 109⟩ ::
      ⟨.instr ⟨.W64, .STP (rg .X22) (rg .X24) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, szs 110⟩ ::
      ⟨.instr ⟨.W64, .RET .X30⟩, szs 111⟩ ::
      ds) d pc ret post := by
  refine s_ldp .X9 .X10 .X16 0 (by omega) l0 l1 hcur0 ?_ ?_ ?_
  · rwa [hh]
  · rwa [hh]
  intro d1 hcur1
  obtain ⟨v0, v1, hcur1, hv0, hv1⟩ : ∃ v w, Inv d1 (upd (upd (r) .X9 v) .X10 w) m st sp ∧ v = l0 ∧ w = l1 := ⟨_, _, hcur1, rfl, rfl⟩
  refine s_ldp .X11 .X12 .X16 16 (by omega) l2 l3 hcur1 ?_ ?_ ?_
  · simpa [upd, hh] using h2
  · simpa [upd, hh] using h3
  intro d2 hcur2
  obtain ⟨v2, v3, hcur2, hv2, hv3⟩ : ∃ v w, Inv d2 (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v) .X12 w) m st sp ∧ v = l2 ∧ w = l3 := ⟨_, _, hcur2, rfl, rfl⟩
  refine s_ldp .X13 .X14 .X16 32 (by omega) seed c1 hcur2 ?_ ?_ ?_
  · simpa [upd, hh] using h4
  · simpa [upd, hh] using h5
  intro d3 hcur3
  obtain ⟨v4, v5, hcur3, hv4, hv5⟩ : ∃ v w, Inv d3 (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v) .X14 w) m st sp ∧ v = seed ∧ w = c1 := ⟨_, _, hcur3, rfl, rfl⟩
  refine s_ldp .X15 .X17 .X16 48 (by omega) c2 c3 hcur3 ?_ ?_ ?_
  · simpa [upd, hh] using h6
  · simpa [upd, hh] using h7
  intro d4 hcur4
  obtain ⟨v6, v7, hcur4, hv6, hv7⟩ : ∃ v w, Inv d4 (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v) .X17 w) m st sp ∧ v = c2 ∧ w = c3 := ⟨_, _, hcur4, rfl, rfl⟩
  refine s_ldp .X18 .X19 .X16 64 (by omega) f1 f2 hcur4 ?_ ?_ ?_
  · simpa [upd, hh] using h8
  · simpa [upd, hh] using h9
  intro d5 hcur5
  obtain ⟨v8, v9, hcur5, hv8, hv9⟩ : ∃ v w, Inv d5 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v) .X19 w) m st sp ∧ v = f1 ∧ w = f2 := ⟨_, _, hcur5, rfl, rfl⟩
  refine s_ldp .X20 .X21 .X16 80 (by omega) m32 pk hcur5 ?_ ?_ ?_
  · simpa [upd, hh] using h10
  · simpa [upd, hh] using h11
  intro d6 hcur6
  obtain ⟨v10, v11, hcur6, hv10, hv11⟩ : ∃ v w, Inv d6 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v) .X21 w) m st sp ∧ v = m32 ∧ w = pk := ⟨_, _, hcur6, rfl, rfl⟩
  refine s_ldp .X22 .X23 .X16 96 (by omega) pad out0 hcur6 ?_ ?_ ?_
  · simpa [upd, hh] using h12
  · simpa [upd, hh] using h13
  intro d7 hcur7
  obtain ⟨v12, v13, hcur7, hv12, hv13⟩ : ∃ v w, Inv d7 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v) .X23 w) m st sp ∧ v = pad ∧ w = out0 := ⟨_, _, hcur7, rfl, rfl⟩
  refine s_movz .X25 0 (by omega) hcur7 ?_
  intro d8 hcur8
  obtain ⟨v14, hcur8, hv14⟩ : ∃ v, Inv d8 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v) m st sp ∧ v = BitVec.ofNat 64 0 := ⟨_, hcur8, rfl⟩
  refine s_and .X24 .X13 .X20 hcur8 ?_
  intro d9 hcur9
  obtain ⟨v15, hcur9, hv15⟩ : ∃ v, Inv d9 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v) m st sp ∧ v = (v4 &&& v10) := ⟨_, hcur9, rfl⟩
  have c_q0 : v15 = q0 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, sp_q0, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor_lsr .X28 .X25 .X21 32 (by omega) hcur9 ?_
  intro d10 hcur10
  obtain ⟨v16, hcur10, hv16⟩ : ∃ v, Inv d10 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v11 32) := ⟨_, hcur10, rfl⟩
  have c_ct : v16 = ct := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv16, c_q0, sp_ct, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_and .X21 .X21 .X20 hcur10 ?_
  intro d11 hcur11
  obtain ⟨v17, hcur11, hv17⟩ : ∃ v, Inv d11 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v) m st sp ∧ v = (v11 &&& v10) := ⟨_, hcur11, rfl⟩
  have c_fv : v17 = fv := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv17, c_q0, c_ct, sp_fv, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_and .X26 .X9 .X20 hcur11 ?_
  intro d12 hcur12
  obtain ⟨v18, hcur12, hv18⟩ : ∃ v, Inv d12 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v) m st sp ∧ v = (v0 &&& v10) := ⟨_, hcur12, rfl⟩
  refine s_madd .X26 .X26 .X14 .X25 hcur12 ?_
  intro d13 hcur13
  obtain ⟨v19, hcur13, hv19⟩ : ∃ v, Inv d13 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v) m st sp ∧ v = (v18 * v5 + v14) := ⟨_, hcur13, rfl⟩
  refine s_eor_lsr .X27 .X25 .X26 17 (by omega) hcur13 ?_
  intro d14 hcur14
  obtain ⟨v20, hcur14, hv20⟩ : ∃ v, Inv d14 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v19 17) := ⟨_, hcur14, rfl⟩
  refine s_eor_lsl .X26 .X27 .X26 15 (by omega) hcur14 ?_
  intro d15 hcur15
  obtain ⟨v21, hcur15, hv21⟩ : ∃ v, Inv d15 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v) m st sp ∧ v = (v20 ^^^ (v19 <<< 15)) := ⟨_, hcur15, rfl⟩
  refine s_madd .X26 .X26 .X15 .X25 hcur15 ?_
  intro d16 hcur16
  obtain ⟨v22, hcur16, hv22⟩ : ∃ v, Inv d16 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v) m st sp ∧ v = (v21 * v6 + v14) := ⟨_, hcur16, rfl⟩
  refine s_and .X26 .X26 .X20 hcur16 ?_
  intro d17 hcur17
  obtain ⟨v23, hcur17, hv23⟩ : ∃ v, Inv d17 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v) m st sp ∧ v = (v22 &&& v10) := ⟨_, hcur17, rfl⟩
  refine s_eor .X24 .X24 .X26 hcur17 ?_
  intro d18 hcur18
  obtain ⟨v24, hcur18, hv24⟩ : ∃ v, Inv d18 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v) m st sp ∧ v = (v15 ^^^ v23) := ⟨_, hcur18, rfl⟩
  refine s_eor_lsr .X27 .X25 .X24 19 (by omega) hcur18 ?_
  intro d19 hcur19
  obtain ⟨v25, hcur19, hv25⟩ : ∃ v, Inv d19 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v24 19) := ⟨_, hcur19, rfl⟩
  refine s_eor_lsl .X24 .X27 .X24 13 (by omega) hcur19 ?_
  intro d20 hcur20
  obtain ⟨v26, hcur20, hv26⟩ : ∃ v, Inv d20 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v) m st sp ∧ v = (v25 ^^^ (v24 <<< 13)) := ⟨_, hcur20, rfl⟩
  refine s_madd .X24 .X24 .X21 .X17 hcur20 ?_
  intro d21 hcur21
  obtain ⟨v27, hcur21, hv27⟩ : ∃ v, Inv d21 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v) m st sp ∧ v = (v26 * v17 + v7) := ⟨_, hcur21, rfl⟩
  refine s_and .X24 .X24 .X20 hcur21 ?_
  intro d22 hcur22
  obtain ⟨v28, hcur22, hv28⟩ : ∃ v, Inv d22 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v) m st sp ∧ v = (v27 &&& v10) := ⟨_, hcur22, rfl⟩
  have c_q1 : v28 = q1 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv18, hv19, hv20, hv21, hv22, hv23, hv24, hv25, hv26, hv27, hv28, c_q0, c_ct, c_fv, sp_w0, sp_a0, sp_b0, sp_k0, sp_d0, sp_e0, sp_g0, sp_q1, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor_lsr .X26 .X25 .X9 32 (by omega) hcur22 ?_
  intro d23 hcur23
  obtain ⟨v29, hcur23, hv29⟩ : ∃ v, Inv d23 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v0 32) := ⟨_, hcur23, rfl⟩
  refine s_madd .X26 .X26 .X14 .X25 hcur23 ?_
  intro d24 hcur24
  obtain ⟨v30, hcur24, hv30⟩ : ∃ v, Inv d24 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v) m st sp ∧ v = (v29 * v5 + v14) := ⟨_, hcur24, rfl⟩
  refine s_eor_lsr .X27 .X25 .X26 17 (by omega) hcur24 ?_
  intro d25 hcur25
  obtain ⟨v31, hcur25, hv31⟩ : ∃ v, Inv d25 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v30 17) := ⟨_, hcur25, rfl⟩
  refine s_eor_lsl .X26 .X27 .X26 15 (by omega) hcur25 ?_
  intro d26 hcur26
  obtain ⟨v32, hcur26, hv32⟩ : ∃ v, Inv d26 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v) m st sp ∧ v = (v31 ^^^ (v30 <<< 15)) := ⟨_, hcur26, rfl⟩
  refine s_madd .X26 .X26 .X15 .X25 hcur26 ?_
  intro d27 hcur27
  obtain ⟨v33, hcur27, hv33⟩ : ∃ v, Inv d27 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v) m st sp ∧ v = (v32 * v6 + v14) := ⟨_, hcur27, rfl⟩
  refine s_and .X26 .X26 .X20 hcur27 ?_
  intro d28 hcur28
  obtain ⟨v34, hcur28, hv34⟩ : ∃ v, Inv d28 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v) m st sp ∧ v = (v33 &&& v10) := ⟨_, hcur28, rfl⟩
  refine s_eor .X24 .X24 .X26 hcur28 ?_
  intro d29 hcur29
  obtain ⟨v35, hcur29, hv35⟩ : ∃ v, Inv d29 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v) m st sp ∧ v = (v28 ^^^ v34) := ⟨_, hcur29, rfl⟩
  refine s_eor_lsr .X27 .X25 .X24 19 (by omega) hcur29 ?_
  intro d30 hcur30
  obtain ⟨v36, hcur30, hv36⟩ : ∃ v, Inv d30 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v35 19) := ⟨_, hcur30, rfl⟩
  refine s_eor_lsl .X24 .X27 .X24 13 (by omega) hcur30 ?_
  intro d31 hcur31
  obtain ⟨v37, hcur31, hv37⟩ : ∃ v, Inv d31 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v) m st sp ∧ v = (v36 ^^^ (v35 <<< 13)) := ⟨_, hcur31, rfl⟩
  refine s_madd .X24 .X24 .X21 .X17 hcur31 ?_
  intro d32 hcur32
  obtain ⟨v38, hcur32, hv38⟩ : ∃ v, Inv d32 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v) m st sp ∧ v = (v37 * v17 + v7) := ⟨_, hcur32, rfl⟩
  refine s_and .X24 .X24 .X20 hcur32 ?_
  intro d33 hcur33
  obtain ⟨v39, hcur33, hv39⟩ : ∃ v, Inv d33 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v) m st sp ∧ v = (v38 &&& v10) := ⟨_, hcur33, rfl⟩
  have c_q2 : v39 = q2 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv29, hv30, hv31, hv32, hv33, hv34, hv35, hv36, hv37, hv38, hv39, c_q0, c_ct, c_fv, c_q1, sp_w1, sp_a1, sp_b1, sp_k1, sp_d1, sp_e1, sp_g1, sp_q2, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_and .X26 .X10 .X20 hcur33 ?_
  intro d34 hcur34
  obtain ⟨v40, hcur34, hv40⟩ : ∃ v, Inv d34 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v) m st sp ∧ v = (v1 &&& v10) := ⟨_, hcur34, rfl⟩
  refine s_madd .X26 .X26 .X14 .X25 hcur34 ?_
  intro d35 hcur35
  obtain ⟨v41, hcur35, hv41⟩ : ∃ v, Inv d35 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v) m st sp ∧ v = (v40 * v5 + v14) := ⟨_, hcur35, rfl⟩
  refine s_eor_lsr .X27 .X25 .X26 17 (by omega) hcur35 ?_
  intro d36 hcur36
  obtain ⟨v42, hcur36, hv42⟩ : ∃ v, Inv d36 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v41 17) := ⟨_, hcur36, rfl⟩
  refine s_eor_lsl .X26 .X27 .X26 15 (by omega) hcur36 ?_
  intro d37 hcur37
  obtain ⟨v43, hcur37, hv43⟩ : ∃ v, Inv d37 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v) m st sp ∧ v = (v42 ^^^ (v41 <<< 15)) := ⟨_, hcur37, rfl⟩
  refine s_madd .X26 .X26 .X15 .X25 hcur37 ?_
  intro d38 hcur38
  obtain ⟨v44, hcur38, hv44⟩ : ∃ v, Inv d38 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v) m st sp ∧ v = (v43 * v6 + v14) := ⟨_, hcur38, rfl⟩
  refine s_and .X26 .X26 .X20 hcur38 ?_
  intro d39 hcur39
  obtain ⟨v45, hcur39, hv45⟩ : ∃ v, Inv d39 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v) m st sp ∧ v = (v44 &&& v10) := ⟨_, hcur39, rfl⟩
  refine s_eor .X24 .X24 .X26 hcur39 ?_
  intro d40 hcur40
  obtain ⟨v46, hcur40, hv46⟩ : ∃ v, Inv d40 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v) m st sp ∧ v = (v39 ^^^ v45) := ⟨_, hcur40, rfl⟩
  refine s_eor_lsr .X27 .X25 .X24 19 (by omega) hcur40 ?_
  intro d41 hcur41
  obtain ⟨v47, hcur41, hv47⟩ : ∃ v, Inv d41 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v46 19) := ⟨_, hcur41, rfl⟩
  refine s_eor_lsl .X24 .X27 .X24 13 (by omega) hcur41 ?_
  intro d42 hcur42
  obtain ⟨v48, hcur42, hv48⟩ : ∃ v, Inv d42 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v) m st sp ∧ v = (v47 ^^^ (v46 <<< 13)) := ⟨_, hcur42, rfl⟩
  refine s_madd .X24 .X24 .X21 .X17 hcur42 ?_
  intro d43 hcur43
  obtain ⟨v49, hcur43, hv49⟩ : ∃ v, Inv d43 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v) m st sp ∧ v = (v48 * v17 + v7) := ⟨_, hcur43, rfl⟩
  refine s_and .X24 .X24 .X20 hcur43 ?_
  intro d44 hcur44
  obtain ⟨v50, hcur44, hv50⟩ : ∃ v, Inv d44 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v) m st sp ∧ v = (v49 &&& v10) := ⟨_, hcur44, rfl⟩
  have c_q3 : v50 = q3 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv40, hv41, hv42, hv43, hv44, hv45, hv46, hv47, hv48, hv49, hv50, c_q0, c_ct, c_fv, c_q1, c_q2, sp_w2, sp_a2, sp_b2, sp_k2, sp_d2, sp_e2, sp_g2, sp_q3, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor_lsr .X26 .X25 .X10 32 (by omega) hcur44 ?_
  intro d45 hcur45
  obtain ⟨v51, hcur45, hv51⟩ : ∃ v, Inv d45 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v1 32) := ⟨_, hcur45, rfl⟩
  refine s_madd .X26 .X26 .X14 .X25 hcur45 ?_
  intro d46 hcur46
  obtain ⟨v52, hcur46, hv52⟩ : ∃ v, Inv d46 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v) m st sp ∧ v = (v51 * v5 + v14) := ⟨_, hcur46, rfl⟩
  refine s_eor_lsr .X27 .X25 .X26 17 (by omega) hcur46 ?_
  intro d47 hcur47
  obtain ⟨v53, hcur47, hv53⟩ : ∃ v, Inv d47 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v52 17) := ⟨_, hcur47, rfl⟩
  refine s_eor_lsl .X26 .X27 .X26 15 (by omega) hcur47 ?_
  intro d48 hcur48
  obtain ⟨v54, hcur48, hv54⟩ : ∃ v, Inv d48 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v) m st sp ∧ v = (v53 ^^^ (v52 <<< 15)) := ⟨_, hcur48, rfl⟩
  refine s_madd .X26 .X26 .X15 .X25 hcur48 ?_
  intro d49 hcur49
  obtain ⟨v55, hcur49, hv55⟩ : ∃ v, Inv d49 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v) m st sp ∧ v = (v54 * v6 + v14) := ⟨_, hcur49, rfl⟩
  refine s_and .X26 .X26 .X20 hcur49 ?_
  intro d50 hcur50
  obtain ⟨v56, hcur50, hv56⟩ : ∃ v, Inv d50 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v) m st sp ∧ v = (v55 &&& v10) := ⟨_, hcur50, rfl⟩
  refine s_eor .X24 .X24 .X26 hcur50 ?_
  intro d51 hcur51
  obtain ⟨v57, hcur51, hv57⟩ : ∃ v, Inv d51 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v) m st sp ∧ v = (v50 ^^^ v56) := ⟨_, hcur51, rfl⟩
  refine s_eor_lsr .X27 .X25 .X24 19 (by omega) hcur51 ?_
  intro d52 hcur52
  obtain ⟨v58, hcur52, hv58⟩ : ∃ v, Inv d52 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v57 19) := ⟨_, hcur52, rfl⟩
  refine s_eor_lsl .X24 .X27 .X24 13 (by omega) hcur52 ?_
  intro d53 hcur53
  obtain ⟨v59, hcur53, hv59⟩ : ∃ v, Inv d53 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v) m st sp ∧ v = (v58 ^^^ (v57 <<< 13)) := ⟨_, hcur53, rfl⟩
  refine s_madd .X24 .X24 .X21 .X17 hcur53 ?_
  intro d54 hcur54
  obtain ⟨v60, hcur54, hv60⟩ : ∃ v, Inv d54 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v) m st sp ∧ v = (v59 * v17 + v7) := ⟨_, hcur54, rfl⟩
  refine s_and .X24 .X24 .X20 hcur54 ?_
  intro d55 hcur55
  obtain ⟨v61, hcur55, hv61⟩ : ∃ v, Inv d55 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v) m st sp ∧ v = (v60 &&& v10) := ⟨_, hcur55, rfl⟩
  have c_q4 : v61 = q4 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv51, hv52, hv53, hv54, hv55, hv56, hv57, hv58, hv59, hv60, hv61, c_q0, c_ct, c_fv, c_q1, c_q2, c_q3, sp_w3, sp_a3, sp_b3, sp_k3, sp_d3, sp_e3, sp_g3, sp_q4, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_and .X26 .X11 .X20 hcur55 ?_
  intro d56 hcur56
  obtain ⟨v62, hcur56, hv62⟩ : ∃ v, Inv d56 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v) m st sp ∧ v = (v2 &&& v10) := ⟨_, hcur56, rfl⟩
  refine s_madd .X26 .X26 .X14 .X25 hcur56 ?_
  intro d57 hcur57
  obtain ⟨v63, hcur57, hv63⟩ : ∃ v, Inv d57 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v) m st sp ∧ v = (v62 * v5 + v14) := ⟨_, hcur57, rfl⟩
  refine s_eor_lsr .X27 .X25 .X26 17 (by omega) hcur57 ?_
  intro d58 hcur58
  obtain ⟨v64, hcur58, hv64⟩ : ∃ v, Inv d58 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v63 17) := ⟨_, hcur58, rfl⟩
  refine s_eor_lsl .X26 .X27 .X26 15 (by omega) hcur58 ?_
  intro d59 hcur59
  obtain ⟨v65, hcur59, hv65⟩ : ∃ v, Inv d59 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v) m st sp ∧ v = (v64 ^^^ (v63 <<< 15)) := ⟨_, hcur59, rfl⟩
  refine s_madd .X26 .X26 .X15 .X25 hcur59 ?_
  intro d60 hcur60
  obtain ⟨v66, hcur60, hv66⟩ : ∃ v, Inv d60 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v) m st sp ∧ v = (v65 * v6 + v14) := ⟨_, hcur60, rfl⟩
  refine s_and .X26 .X26 .X20 hcur60 ?_
  intro d61 hcur61
  obtain ⟨v67, hcur61, hv67⟩ : ∃ v, Inv d61 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v) m st sp ∧ v = (v66 &&& v10) := ⟨_, hcur61, rfl⟩
  refine s_eor .X24 .X24 .X26 hcur61 ?_
  intro d62 hcur62
  obtain ⟨v68, hcur62, hv68⟩ : ∃ v, Inv d62 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v) m st sp ∧ v = (v61 ^^^ v67) := ⟨_, hcur62, rfl⟩
  refine s_eor_lsr .X27 .X25 .X24 19 (by omega) hcur62 ?_
  intro d63 hcur63
  obtain ⟨v69, hcur63, hv69⟩ : ∃ v, Inv d63 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v68 19) := ⟨_, hcur63, rfl⟩
  refine s_eor_lsl .X24 .X27 .X24 13 (by omega) hcur63 ?_
  intro d64 hcur64
  obtain ⟨v70, hcur64, hv70⟩ : ∃ v, Inv d64 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v) m st sp ∧ v = (v69 ^^^ (v68 <<< 13)) := ⟨_, hcur64, rfl⟩
  refine s_madd .X24 .X24 .X21 .X17 hcur64 ?_
  intro d65 hcur65
  obtain ⟨v71, hcur65, hv71⟩ : ∃ v, Inv d65 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v) m st sp ∧ v = (v70 * v17 + v7) := ⟨_, hcur65, rfl⟩
  refine s_and .X24 .X24 .X20 hcur65 ?_
  intro d66 hcur66
  obtain ⟨v72, hcur66, hv72⟩ : ∃ v, Inv d66 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v) m st sp ∧ v = (v71 &&& v10) := ⟨_, hcur66, rfl⟩
  have c_q5 : v72 = q5 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv62, hv63, hv64, hv65, hv66, hv67, hv68, hv69, hv70, hv71, hv72, c_q0, c_ct, c_fv, c_q1, c_q2, c_q3, c_q4, sp_w4, sp_a4, sp_b4, sp_k4, sp_d4, sp_e4, sp_g4, sp_q5, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor_lsr .X26 .X25 .X11 32 (by omega) hcur66 ?_
  intro d67 hcur67
  obtain ⟨v73, hcur67, hv73⟩ : ∃ v, Inv d67 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v2 32) := ⟨_, hcur67, rfl⟩
  refine s_madd .X26 .X26 .X14 .X25 hcur67 ?_
  intro d68 hcur68
  obtain ⟨v74, hcur68, hv74⟩ : ∃ v, Inv d68 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v) m st sp ∧ v = (v73 * v5 + v14) := ⟨_, hcur68, rfl⟩
  refine s_eor_lsr .X27 .X25 .X26 17 (by omega) hcur68 ?_
  intro d69 hcur69
  obtain ⟨v75, hcur69, hv75⟩ : ∃ v, Inv d69 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v74 17) := ⟨_, hcur69, rfl⟩
  refine s_eor_lsl .X26 .X27 .X26 15 (by omega) hcur69 ?_
  intro d70 hcur70
  obtain ⟨v76, hcur70, hv76⟩ : ∃ v, Inv d70 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v) m st sp ∧ v = (v75 ^^^ (v74 <<< 15)) := ⟨_, hcur70, rfl⟩
  refine s_madd .X26 .X26 .X15 .X25 hcur70 ?_
  intro d71 hcur71
  obtain ⟨v77, hcur71, hv77⟩ : ∃ v, Inv d71 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v) m st sp ∧ v = (v76 * v6 + v14) := ⟨_, hcur71, rfl⟩
  refine s_and .X26 .X26 .X20 hcur71 ?_
  intro d72 hcur72
  obtain ⟨v78, hcur72, hv78⟩ : ∃ v, Inv d72 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v) m st sp ∧ v = (v77 &&& v10) := ⟨_, hcur72, rfl⟩
  refine s_eor .X24 .X24 .X26 hcur72 ?_
  intro d73 hcur73
  obtain ⟨v79, hcur73, hv79⟩ : ∃ v, Inv d73 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v) m st sp ∧ v = (v72 ^^^ v78) := ⟨_, hcur73, rfl⟩
  refine s_eor_lsr .X27 .X25 .X24 19 (by omega) hcur73 ?_
  intro d74 hcur74
  obtain ⟨v80, hcur74, hv80⟩ : ∃ v, Inv d74 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v79 19) := ⟨_, hcur74, rfl⟩
  refine s_eor_lsl .X24 .X27 .X24 13 (by omega) hcur74 ?_
  intro d75 hcur75
  obtain ⟨v81, hcur75, hv81⟩ : ∃ v, Inv d75 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v) m st sp ∧ v = (v80 ^^^ (v79 <<< 13)) := ⟨_, hcur75, rfl⟩
  refine s_madd .X24 .X24 .X21 .X17 hcur75 ?_
  intro d76 hcur76
  obtain ⟨v82, hcur76, hv82⟩ : ∃ v, Inv d76 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v) m st sp ∧ v = (v81 * v17 + v7) := ⟨_, hcur76, rfl⟩
  refine s_and .X24 .X24 .X20 hcur76 ?_
  intro d77 hcur77
  obtain ⟨v83, hcur77, hv83⟩ : ∃ v, Inv d77 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v) m st sp ∧ v = (v82 &&& v10) := ⟨_, hcur77, rfl⟩
  have c_q6 : v83 = q6 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv73, hv74, hv75, hv76, hv77, hv78, hv79, hv80, hv81, hv82, hv83, c_q0, c_ct, c_fv, c_q1, c_q2, c_q3, c_q4, c_q5, sp_w5, sp_a5, sp_b5, sp_k5, sp_d5, sp_e5, sp_g5, sp_q6, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_and .X26 .X12 .X20 hcur77 ?_
  intro d78 hcur78
  obtain ⟨v84, hcur78, hv84⟩ : ∃ v, Inv d78 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v) m st sp ∧ v = (v3 &&& v10) := ⟨_, hcur78, rfl⟩
  refine s_madd .X26 .X26 .X14 .X25 hcur78 ?_
  intro d79 hcur79
  obtain ⟨v85, hcur79, hv85⟩ : ∃ v, Inv d79 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v) m st sp ∧ v = (v84 * v5 + v14) := ⟨_, hcur79, rfl⟩
  refine s_eor_lsr .X27 .X25 .X26 17 (by omega) hcur79 ?_
  intro d80 hcur80
  obtain ⟨v86, hcur80, hv86⟩ : ∃ v, Inv d80 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v85 17) := ⟨_, hcur80, rfl⟩
  refine s_eor_lsl .X26 .X27 .X26 15 (by omega) hcur80 ?_
  intro d81 hcur81
  obtain ⟨v87, hcur81, hv87⟩ : ∃ v, Inv d81 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v) m st sp ∧ v = (v86 ^^^ (v85 <<< 15)) := ⟨_, hcur81, rfl⟩
  refine s_madd .X26 .X26 .X15 .X25 hcur81 ?_
  intro d82 hcur82
  obtain ⟨v88, hcur82, hv88⟩ : ∃ v, Inv d82 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v) m st sp ∧ v = (v87 * v6 + v14) := ⟨_, hcur82, rfl⟩
  refine s_and .X26 .X26 .X20 hcur82 ?_
  intro d83 hcur83
  obtain ⟨v89, hcur83, hv89⟩ : ∃ v, Inv d83 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v) m st sp ∧ v = (v88 &&& v10) := ⟨_, hcur83, rfl⟩
  refine s_eor .X24 .X24 .X26 hcur83 ?_
  intro d84 hcur84
  obtain ⟨v90, hcur84, hv90⟩ : ∃ v, Inv d84 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v) m st sp ∧ v = (v83 ^^^ v89) := ⟨_, hcur84, rfl⟩
  refine s_eor_lsr .X27 .X25 .X24 19 (by omega) hcur84 ?_
  intro d85 hcur85
  obtain ⟨v91, hcur85, hv91⟩ : ∃ v, Inv d85 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v90 19) := ⟨_, hcur85, rfl⟩
  refine s_eor_lsl .X24 .X27 .X24 13 (by omega) hcur85 ?_
  intro d86 hcur86
  obtain ⟨v92, hcur86, hv92⟩ : ∃ v, Inv d86 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v) m st sp ∧ v = (v91 ^^^ (v90 <<< 13)) := ⟨_, hcur86, rfl⟩
  refine s_madd .X24 .X24 .X21 .X17 hcur86 ?_
  intro d87 hcur87
  obtain ⟨v93, hcur87, hv93⟩ : ∃ v, Inv d87 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v) m st sp ∧ v = (v92 * v17 + v7) := ⟨_, hcur87, rfl⟩
  refine s_and .X24 .X24 .X20 hcur87 ?_
  intro d88 hcur88
  obtain ⟨v94, hcur88, hv94⟩ : ∃ v, Inv d88 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v) m st sp ∧ v = (v93 &&& v10) := ⟨_, hcur88, rfl⟩
  have c_q7 : v94 = q7 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv84, hv85, hv86, hv87, hv88, hv89, hv90, hv91, hv92, hv93, hv94, c_q0, c_ct, c_fv, c_q1, c_q2, c_q3, c_q4, c_q5, c_q6, sp_w6, sp_a6, sp_b6, sp_k6, sp_d6, sp_e6, sp_g6, sp_q7, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor_lsr .X26 .X25 .X12 32 (by omega) hcur88 ?_
  intro d89 hcur89
  obtain ⟨v95, hcur89, hv95⟩ : ∃ v, Inv d89 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v3 32) := ⟨_, hcur89, rfl⟩
  refine s_madd .X26 .X26 .X14 .X25 hcur89 ?_
  intro d90 hcur90
  obtain ⟨v96, hcur90, hv96⟩ : ∃ v, Inv d90 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v) m st sp ∧ v = (v95 * v5 + v14) := ⟨_, hcur90, rfl⟩
  refine s_eor_lsr .X27 .X25 .X26 17 (by omega) hcur90 ?_
  intro d91 hcur91
  obtain ⟨v97, hcur91, hv97⟩ : ∃ v, Inv d91 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v96 17) := ⟨_, hcur91, rfl⟩
  refine s_eor_lsl .X26 .X27 .X26 15 (by omega) hcur91 ?_
  intro d92 hcur92
  obtain ⟨v98, hcur92, hv98⟩ : ∃ v, Inv d92 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v) m st sp ∧ v = (v97 ^^^ (v96 <<< 15)) := ⟨_, hcur92, rfl⟩
  refine s_madd .X26 .X26 .X15 .X25 hcur92 ?_
  intro d93 hcur93
  obtain ⟨v99, hcur93, hv99⟩ : ∃ v, Inv d93 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v) m st sp ∧ v = (v98 * v6 + v14) := ⟨_, hcur93, rfl⟩
  refine s_and .X26 .X26 .X20 hcur93 ?_
  intro d94 hcur94
  obtain ⟨v100, hcur94, hv100⟩ : ∃ v, Inv d94 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v) m st sp ∧ v = (v99 &&& v10) := ⟨_, hcur94, rfl⟩
  refine s_eor .X24 .X24 .X26 hcur94 ?_
  intro d95 hcur95
  obtain ⟨v101, hcur95, hv101⟩ : ∃ v, Inv d95 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v) m st sp ∧ v = (v94 ^^^ v100) := ⟨_, hcur95, rfl⟩
  refine s_eor_lsr .X27 .X25 .X24 19 (by omega) hcur95 ?_
  intro d96 hcur96
  obtain ⟨v102, hcur96, hv102⟩ : ∃ v, Inv d96 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v101 19) := ⟨_, hcur96, rfl⟩
  refine s_eor_lsl .X24 .X27 .X24 13 (by omega) hcur96 ?_
  intro d97 hcur97
  obtain ⟨v103, hcur97, hv103⟩ : ∃ v, Inv d97 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v) m st sp ∧ v = (v102 ^^^ (v101 <<< 13)) := ⟨_, hcur97, rfl⟩
  refine s_madd .X24 .X24 .X21 .X17 hcur97 ?_
  intro d98 hcur98
  obtain ⟨v104, hcur98, hv104⟩ : ∃ v, Inv d98 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v) m st sp ∧ v = (v103 * v17 + v7) := ⟨_, hcur98, rfl⟩
  refine s_and .X24 .X24 .X20 hcur98 ?_
  intro d99 hcur99
  obtain ⟨v105, hcur99, hv105⟩ : ∃ v, Inv d99 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v) m st sp ∧ v = (v104 &&& v10) := ⟨_, hcur99, rfl⟩
  have c_q8 : v105 = q8 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv95, hv96, hv97, hv98, hv99, hv100, hv101, hv102, hv103, hv104, hv105, c_q0, c_ct, c_fv, c_q1, c_q2, c_q3, c_q4, c_q5, c_q6, c_q7, sp_w7, sp_a7, sp_b7, sp_k7, sp_d7, sp_e7, sp_g7, sp_q8, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor .X24 .X24 .X28 hcur99 ?_
  intro d100 hcur100
  obtain ⟨v106, hcur100, hv106⟩ : ∃ v, Inv d100 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v) m st sp ∧ v = (v105 ^^^ v16) := ⟨_, hcur100, rfl⟩
  have c_r0 : v106 = r0 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv106, c_q0, c_ct, c_fv, c_q1, c_q2, c_q3, c_q4, c_q5, c_q6, c_q7, c_q8, sp_r0, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor_lsr .X27 .X25 .X24 16 (by omega) hcur100 ?_
  intro d101 hcur101
  obtain ⟨v107, hcur101, hv107⟩ : ∃ v, Inv d101 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v106 16) := ⟨_, hcur101, rfl⟩
  refine s_eor .X24 .X24 .X27 hcur101 ?_
  intro d102 hcur102
  obtain ⟨v108, hcur102, hv108⟩ : ∃ v, Inv d102 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v107) .X24 v) m st sp ∧ v = (v106 ^^^ v107) := ⟨_, hcur102, rfl⟩
  refine s_madd .X24 .X24 .X18 .X25 hcur102 ?_
  intro d103 hcur103
  obtain ⟨v109, hcur103, hv109⟩ : ∃ v, Inv d103 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v107) .X24 v108) .X24 v) m st sp ∧ v = (v108 * v8 + v14) := ⟨_, hcur103, rfl⟩
  refine s_and .X24 .X24 .X20 hcur103 ?_
  intro d104 hcur104
  obtain ⟨v110, hcur104, hv110⟩ : ∃ v, Inv d104 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v107) .X24 v108) .X24 v109) .X24 v) m st sp ∧ v = (v109 &&& v10) := ⟨_, hcur104, rfl⟩
  have c_r2 : v110 = r2 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv107, hv108, hv109, hv110, c_q0, c_ct, c_fv, c_q1, c_q2, c_q3, c_q4, c_q5, c_q6, c_q7, c_q8, c_r0, sp_r1, sp_r2, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor_lsr .X27 .X25 .X24 13 (by omega) hcur104 ?_
  intro d105 hcur105
  obtain ⟨v111, hcur105, hv111⟩ : ∃ v, Inv d105 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v107) .X24 v108) .X24 v109) .X24 v110) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v110 13) := ⟨_, hcur105, rfl⟩
  refine s_eor .X24 .X24 .X27 hcur105 ?_
  intro d106 hcur106
  obtain ⟨v112, hcur106, hv112⟩ : ∃ v, Inv d106 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v107) .X24 v108) .X24 v109) .X24 v110) .X27 v111) .X24 v) m st sp ∧ v = (v110 ^^^ v111) := ⟨_, hcur106, rfl⟩
  refine s_madd .X24 .X24 .X19 .X25 hcur106 ?_
  intro d107 hcur107
  obtain ⟨v113, hcur107, hv113⟩ : ∃ v, Inv d107 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v107) .X24 v108) .X24 v109) .X24 v110) .X27 v111) .X24 v112) .X24 v) m st sp ∧ v = (v112 * v9 + v14) := ⟨_, hcur107, rfl⟩
  refine s_and .X24 .X24 .X20 hcur107 ?_
  intro d108 hcur108
  obtain ⟨v114, hcur108, hv114⟩ : ∃ v, Inv d108 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v107) .X24 v108) .X24 v109) .X24 v110) .X27 v111) .X24 v112) .X24 v113) .X24 v) m st sp ∧ v = (v113 &&& v10) := ⟨_, hcur108, rfl⟩
  have c_r4 : v114 = r4 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv111, hv112, hv113, hv114, c_q0, c_ct, c_fv, c_q1, c_q2, c_q3, c_q4, c_q5, c_q6, c_q7, c_q8, c_r0, c_r2, sp_r3, sp_r4, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor_lsr .X27 .X25 .X24 16 (by omega) hcur108 ?_
  intro d109 hcur109
  obtain ⟨v115, hcur109, hv115⟩ : ∃ v, Inv d109 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v107) .X24 v108) .X24 v109) .X24 v110) .X27 v111) .X24 v112) .X24 v113) .X24 v114) .X27 v) m st sp ∧ v = (v14 ^^^ BitVec.ushiftRight v114 16) := ⟨_, hcur109, rfl⟩
  refine s_eor .X24 .X24 .X27 hcur109 ?_
  intro d110 hcur110
  obtain ⟨v116, hcur110, hv116⟩ : ∃ v, Inv d110 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v107) .X24 v108) .X24 v109) .X24 v110) .X27 v111) .X24 v112) .X24 v113) .X24 v114) .X27 v115) .X24 v) m st sp ∧ v = (v114 ^^^ v115) := ⟨_, hcur110, rfl⟩
  have c_dg : v116 = dg := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv115, hv116, c_q0, c_ct, c_fv, c_q1, c_q2, c_q3, c_q4, c_q5, c_q6, c_q7, c_q8, c_r0, c_r2, c_r4, sp_dg, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  have hR16 : (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v107) .X24 v108) .X24 v109) .X24 v110) .X27 v111) .X24 v112) .X24 v113) .X24 v114) .X27 v115) .X24 v116) .X16 = h := by rw [upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _]; exact hh
  have hR22 : (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v107) .X24 v108) .X24 v109) .X24 v110) .X27 v111) .X24 v112) .X24 v113) .X24 v114) .X27 v115) .X24 v116) .X22 = v12 := by rw [upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_self]
  have hR24 : (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X22 v12) .X23 v13) .X25 v14) .X24 v15) .X28 v16) .X21 v17) .X26 v18) .X26 v19) .X27 v20) .X26 v21) .X26 v22) .X26 v23) .X24 v24) .X27 v25) .X24 v26) .X24 v27) .X24 v28) .X26 v29) .X26 v30) .X27 v31) .X26 v32) .X26 v33) .X26 v34) .X24 v35) .X27 v36) .X24 v37) .X24 v38) .X24 v39) .X26 v40) .X26 v41) .X27 v42) .X26 v43) .X26 v44) .X26 v45) .X24 v46) .X27 v47) .X24 v48) .X24 v49) .X24 v50) .X26 v51) .X26 v52) .X27 v53) .X26 v54) .X26 v55) .X26 v56) .X24 v57) .X27 v58) .X24 v59) .X24 v60) .X24 v61) .X26 v62) .X26 v63) .X27 v64) .X26 v65) .X26 v66) .X26 v67) .X24 v68) .X27 v69) .X24 v70) .X24 v71) .X24 v72) .X26 v73) .X26 v74) .X27 v75) .X26 v76) .X26 v77) .X26 v78) .X24 v79) .X27 v80) .X24 v81) .X24 v82) .X24 v83) .X26 v84) .X26 v85) .X27 v86) .X26 v87) .X26 v88) .X26 v89) .X24 v90) .X27 v91) .X24 v92) .X24 v93) .X24 v94) .X26 v95) .X26 v96) .X27 v97) .X26 v98) .X26 v99) .X26 v100) .X24 v101) .X27 v102) .X24 v103) .X24 v104) .X24 v105) .X24 v106) .X27 v107) .X24 v108) .X24 v109) .X24 v110) .X27 v111) .X24 v112) .X24 v113) .X24 v114) .X27 v115) .X24 v116) .X24 = v116 := upd_self _ _ _
  refine s_stp .X22 .X24 .X16 96 (by omega) hcur110 ?_ ?_ ?_
  · rw [hR16]; exact loadInt_exists_of_mapped (mapped_of_lane (j := 12) (v := pad) h12)
  · rw [hR16, hR22, hv12]; exact loadInt_exists_of_mapped (mapped_storeInt (a := h + BitVec.ofNat 64 104) (a' := h + BitVec.ofNat 64 96) (v := pad.toInt) (mapped_of_lane (j := 13) (v := out0) h13))
  intro d111 hcur111
  refine s_ret hcur111 ?_
  intro d112 hcur112
  refine cont d112 _ ⟨hcur112.regs, ?_, hcur112.status, hcur112.sp_eq⟩ ?_
  · rw [hcur112.dmem, hR16, hR22, hR24, hv12, c_dg]
    rfl
  · exact hR16

def progList : Program :=
  [.instr ⟨.W64, .LDP (rg .X9) (rg .X10) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 0), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X11) (rg .X12) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 16), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X13) (rg .X14) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 32), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X15) (rg .X17) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 48), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X18) (rg .X19) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 64), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X20) (rg .X21) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 80), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X22) (rg .X23) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, .instr ⟨.W64, .MOVZ (rg .X25) (.int64 (Int64.ofNat 0)) .LSL0⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X13) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X28) (rg .X25) { reg := rg .X21, amount := Int64.ofNat 32, shift := .LSR }⟩, .instr ⟨.W64, .AND_s (rg .X21) (rg .X21) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X9) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X9, amount := Int64.ofNat 32, shift := .LSR }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X10) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X10, amount := Int64.ofNat 32, shift := .LSR }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X11) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X11, amount := Int64.ofNat 32, shift := .LSR }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X12) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X12, amount := Int64.ofNat 32, shift := .LSR }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X28, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 16, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X18) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X19) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 16, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .STP (rg .X22) (rg .X24) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, .instr ⟨.W64, .RET .X30⟩]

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
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X13) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 8⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X28) (rg .X25) { reg := rg .X21, amount := Int64.ofNat 32, shift := .LSR }⟩, layout.instrSize 9⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X21) (rg .X21) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 10⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X9) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 11⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, layout.instrSize 12⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, layout.instrSize 13⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, layout.instrSize 14⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, layout.instrSize 15⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 16⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, layout.instrSize 17⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, layout.instrSize 18⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, layout.instrSize 19⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, layout.instrSize 20⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 21⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X9, amount := Int64.ofNat 32, shift := .LSR }⟩, layout.instrSize 22⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, layout.instrSize 23⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, layout.instrSize 24⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, layout.instrSize 25⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, layout.instrSize 26⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 27⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, layout.instrSize 28⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, layout.instrSize 29⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, layout.instrSize 30⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, layout.instrSize 31⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 32⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X10) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 33⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, layout.instrSize 34⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, layout.instrSize 35⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, layout.instrSize 36⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, layout.instrSize 37⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 38⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, layout.instrSize 39⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, layout.instrSize 40⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, layout.instrSize 41⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, layout.instrSize 42⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 43⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X10, amount := Int64.ofNat 32, shift := .LSR }⟩, layout.instrSize 44⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, layout.instrSize 45⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, layout.instrSize 46⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, layout.instrSize 47⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, layout.instrSize 48⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 49⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, layout.instrSize 50⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, layout.instrSize 51⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, layout.instrSize 52⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, layout.instrSize 53⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 54⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X11) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 55⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, layout.instrSize 56⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, layout.instrSize 57⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, layout.instrSize 58⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, layout.instrSize 59⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 60⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, layout.instrSize 61⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, layout.instrSize 62⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, layout.instrSize 63⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, layout.instrSize 64⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 65⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X11, amount := Int64.ofNat 32, shift := .LSR }⟩, layout.instrSize 66⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, layout.instrSize 67⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, layout.instrSize 68⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, layout.instrSize 69⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, layout.instrSize 70⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 71⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, layout.instrSize 72⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, layout.instrSize 73⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, layout.instrSize 74⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, layout.instrSize 75⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 76⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X12) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 77⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, layout.instrSize 78⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, layout.instrSize 79⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, layout.instrSize 80⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, layout.instrSize 81⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 82⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, layout.instrSize 83⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, layout.instrSize 84⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, layout.instrSize 85⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, layout.instrSize 86⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 87⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X12, amount := Int64.ofNat 32, shift := .LSR }⟩, layout.instrSize 88⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, layout.instrSize 89⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, layout.instrSize 90⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, layout.instrSize 91⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, layout.instrSize 92⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 93⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, layout.instrSize 94⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, layout.instrSize 95⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, layout.instrSize 96⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, layout.instrSize 97⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 98⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X28, amount := 0, shift := .LSL }⟩, layout.instrSize 99⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 16, shift := .LSR }⟩, layout.instrSize 100⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, layout.instrSize 101⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X18) (rg .X25)⟩, layout.instrSize 102⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 103⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSR }⟩, layout.instrSize 104⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, layout.instrSize 105⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X19) (rg .X25)⟩, layout.instrSize 106⟩ ::
      ⟨.instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, layout.instrSize 107⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 16, shift := .LSR }⟩, layout.instrSize 108⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, layout.instrSize 109⟩ ::
      ⟨.instr ⟨.W64, .STP (rg .X22) (rg .X24) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, layout.instrSize 110⟩ ::
      ⟨.instr ⟨.W64, .RET .X30⟩, layout.instrSize 111⟩ ::
      (layout progList).program.drop 112 := by
  letI := ex.labels
  have hstart : layout.start = ex.addrOf 0 := by
    rw [hex]; exact (layout progList).addrOf_zero.symm
  have hsplit : progList = [.instr ⟨.W64, .LDP (rg .X9) (rg .X10) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 0), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X11) (rg .X12) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 16), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X13) (rg .X14) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 32), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X15) (rg .X17) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 48), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X18) (rg .X19) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 64), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X20) (rg .X21) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 80), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X22) (rg .X23) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, .instr ⟨.W64, .MOVZ (rg .X25) (.int64 (Int64.ofNat 0)) .LSL0⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X13) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X28) (rg .X25) { reg := rg .X21, amount := Int64.ofNat 32, shift := .LSR }⟩, .instr ⟨.W64, .AND_s (rg .X21) (rg .X21) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X9) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X9, amount := Int64.ofNat 32, shift := .LSR }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X10) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X10, amount := Int64.ofNat 32, shift := .LSR }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X11) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X11, amount := Int64.ofNat 32, shift := .LSR }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X12) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X25) { reg := rg .X12, amount := Int64.ofNat 32, shift := .LSR }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X14) (rg .X25)⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X26, amount := Int64.ofNat 17, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X26) (rg .X27) { reg := rg .X26, amount := Int64.ofNat 15, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X26) (rg .X26) (rg .X15) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X26) (rg .X26) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 19, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X27) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X21) (rg .X17)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X28, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 16, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X18) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 13, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X24) (rg .X24) (rg .X19) (rg .X25)⟩, .instr ⟨.W64, .AND_s (rg .X24) (rg .X24) { reg := rg .X20, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X27) (rg .X25) { reg := rg .X24, amount := Int64.ofNat 16, shift := .LSR }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .STP (rg .X22) (rg .X24) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, .instr ⟨.W64, .RET .X30⟩] ++ progList.drop 112 := rfl
  rw [hstart, directivesFrom_addrOf
    (fun k hk => absurd hk (Nat.not_lt_zero k))]
  rw [layout_program_mapIdx, drop_mapIdx']
  generalize hds : (progList.drop 112).mapIdx (fun i d =>
      (⟨d, layout.size d (i + 112)⟩ : Kraken.Sized Directive)) = ds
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
    (mz25 rt : Directive)
    (hmz25 : mz25 = di (.MOVZ (rg64 .X25) 0 .LSL0))
    (hrt : rt = .instr ⟨.W64, .RET .X30⟩)
    (g : XReg → Reg64s → BitVec 64)
    (hg : ∀ a s, g a s = s.getRegOrZr (rg64 a))
    (laneAt : MachineData → BitVec 64 → Nat → BitVec 64 → Prop)
    (hlaneAt : ∀ d h i v, laneAt d h i v =
      (Mem.loadBytes d.dmem (h + BitVec.ofNat 64 (8 * i)) 8 =
        some (Int.toBytes 8 v.toNat)))
    (prog : Program)
    (hprog : prog = (c (p 0 .X9 .X10 .X16) (c (p 16 .X11 .X12 .X16) (c (p 32 .X13 .X14 .X16) (c (p 48 .X15 .X17 .X16) (c (p 64 .X18 .X19 .X16) (c (p 80 .X20 .X21 .X16) (c (p 96 .X22 .X23 .X16) (c mz25 (c (d3 .X24 .X13 .X20) (c (xr .X28 .X25 .X21 32) (c (d3 .X21 .X21 .X20) (c (d3 .X26 .X9 .X20) (c (md .X26 .X26 .X14 .X25) (c (xr .X27 .X25 .X26 17) (c (xl .X26 .X27 .X26 15) (c (md .X26 .X26 .X15 .X25) (c (d3 .X26 .X26 .X20) (c (e3 .X24 .X24 .X26) (c (xr .X27 .X25 .X24 19) (c (xl .X24 .X27 .X24 13) (c (md .X24 .X24 .X21 .X17) (c (d3 .X24 .X24 .X20) (c (xr .X26 .X25 .X9 32) (c (md .X26 .X26 .X14 .X25) (c (xr .X27 .X25 .X26 17) (c (xl .X26 .X27 .X26 15) (c (md .X26 .X26 .X15 .X25) (c (d3 .X26 .X26 .X20) (c (e3 .X24 .X24 .X26) (c (xr .X27 .X25 .X24 19) (c (xl .X24 .X27 .X24 13) (c (md .X24 .X24 .X21 .X17) (c (d3 .X24 .X24 .X20) (c (d3 .X26 .X10 .X20) (c (md .X26 .X26 .X14 .X25) (c (xr .X27 .X25 .X26 17) (c (xl .X26 .X27 .X26 15) (c (md .X26 .X26 .X15 .X25) (c (d3 .X26 .X26 .X20) (c (e3 .X24 .X24 .X26) (c (xr .X27 .X25 .X24 19) (c (xl .X24 .X27 .X24 13) (c (md .X24 .X24 .X21 .X17) (c (d3 .X24 .X24 .X20) (c (xr .X26 .X25 .X10 32) (c (md .X26 .X26 .X14 .X25) (c (xr .X27 .X25 .X26 17) (c (xl .X26 .X27 .X26 15) (c (md .X26 .X26 .X15 .X25) (c (d3 .X26 .X26 .X20) (c (e3 .X24 .X24 .X26) (c (xr .X27 .X25 .X24 19) (c (xl .X24 .X27 .X24 13) (c (md .X24 .X24 .X21 .X17) (c (d3 .X24 .X24 .X20) (c (d3 .X26 .X11 .X20) (c (md .X26 .X26 .X14 .X25) (c (xr .X27 .X25 .X26 17) (c (xl .X26 .X27 .X26 15) (c (md .X26 .X26 .X15 .X25) (c (d3 .X26 .X26 .X20) (c (e3 .X24 .X24 .X26) (c (xr .X27 .X25 .X24 19) (c (xl .X24 .X27 .X24 13) (c (md .X24 .X24 .X21 .X17) (c (d3 .X24 .X24 .X20) (c (xr .X26 .X25 .X11 32) (c (md .X26 .X26 .X14 .X25) (c (xr .X27 .X25 .X26 17) (c (xl .X26 .X27 .X26 15) (c (md .X26 .X26 .X15 .X25) (c (d3 .X26 .X26 .X20) (c (e3 .X24 .X24 .X26) (c (xr .X27 .X25 .X24 19) (c (xl .X24 .X27 .X24 13) (c (md .X24 .X24 .X21 .X17) (c (d3 .X24 .X24 .X20) (c (d3 .X26 .X12 .X20) (c (md .X26 .X26 .X14 .X25) (c (xr .X27 .X25 .X26 17) (c (xl .X26 .X27 .X26 15) (c (md .X26 .X26 .X15 .X25) (c (d3 .X26 .X26 .X20) (c (e3 .X24 .X24 .X26) (c (xr .X27 .X25 .X24 19) (c (xl .X24 .X27 .X24 13) (c (md .X24 .X24 .X21 .X17) (c (d3 .X24 .X24 .X20) (c (xr .X26 .X25 .X12 32) (c (md .X26 .X26 .X14 .X25) (c (xr .X27 .X25 .X26 17) (c (xl .X26 .X27 .X26 15) (c (md .X26 .X26 .X15 .X25) (c (d3 .X26 .X26 .X20) (c (e3 .X24 .X24 .X26) (c (xr .X27 .X25 .X24 19) (c (xl .X24 .X27 .X24 13) (c (md .X24 .X24 .X21 .X17) (c (d3 .X24 .X24 .X20) (c (e3 .X24 .X24 .X28) (c (xr .X27 .X25 .X24 16) (c (e3 .X24 .X24 .X27) (c (md .X24 .X24 .X18 .X25) (c (d3 .X24 .X24 .X20) (c (xr .X27 .X25 .X24 13) (c (e3 .X24 .X24 .X27) (c (md .X24 .X24 .X19 .X25) (c (d3 .X24 .X24 .X20) (c (xr .X27 .X25 .X24 16) (c (e3 .X24 .X24 .X27) (c (q 96 .X22 .X24 .X16) (c rt ([]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    [layout : Layout] (ex : Executable) (hex : ex = layout prog)
    (hsize : Nat.lt (ex.sizeBefore 112) (Nat.pow 2 64))
    (d : MachineData)
    (h ra l0 l1 l2 l3 seed c1 c2 c3 f1 f2 m32 pk pad out0 q0 ct fv w0 a0 b0 k0 d0 e0 g0 q1 w1 a1 b1 k1 d1 e1 g1 q2 w2 a2 b2 k2 d2 e2 g2 q3 w3 a3 b3 k3 d3 e3 g3 q4 w4 a4 b4 k4 d4 e4 g4 q5 w5 a5 b5 k5 d5 e5 g5 q6 w6 a6 b6 k6 d6 e6 g6 q7 w7 a7 b7 k7 d7 e7 g7 q8 r0 r1 r2 r3 r4 dg : BitVec 64)
    (hh : g .X16 d.regs = h)
    (hra : g .X30 d.regs = ra)
    (hinit : laneAt d h 0 l0 ∧ laneAt d h 1 l1 ∧ laneAt d h 2 l2 ∧ laneAt d h 3 l3 ∧ laneAt d h 4 seed ∧ laneAt d h 5 c1 ∧ laneAt d h 6 c2 ∧ laneAt d h 7 c3 ∧ laneAt d h 8 f1 ∧ laneAt d h 9 f2 ∧ laneAt d h 10 m32 ∧ laneAt d h 11 pk ∧ laneAt d h 12 pad ∧ laneAt d h 13 out0 ∧ eq c1 (BitVec.ofNat 64 0xCC9E2D51) ∧ eq c2 (BitVec.ofNat 64 0x1B873593) ∧ eq c3 (BitVec.ofNat 64 0xE6546B64) ∧ eq f1 (BitVec.ofNat 64 0x85EBCA6B) ∧ eq f2 (BitVec.ofNat 64 0xC2B2AE35) ∧ eq m32 (BitVec.ofNat 64 0xFFFFFFFF) ∧ eq pk (BitVec.ofNat 64 137438953477))
    (hspec : eq q0 (an seed m32) ∧ eq ct (sr pk 32) ∧ eq fv (an pk m32) ∧ eq w0 (an l0 m32) ∧ eq a0 (mu w0 c1) ∧ eq b0 (xb (sr a0 17) (sl a0 15)) ∧ eq k0 (an (mu b0 c2) m32) ∧ eq d0 (xb q0 k0) ∧ eq e0 (xb (sr d0 19) (sl d0 13)) ∧ eq g0 (ad (mu e0 fv) c3) ∧ eq q1 (an g0 m32) ∧ eq w1 (sr l0 32) ∧ eq a1 (mu w1 c1) ∧ eq b1 (xb (sr a1 17) (sl a1 15)) ∧ eq k1 (an (mu b1 c2) m32) ∧ eq d1 (xb q1 k1) ∧ eq e1 (xb (sr d1 19) (sl d1 13)) ∧ eq g1 (ad (mu e1 fv) c3) ∧ eq q2 (an g1 m32) ∧ eq w2 (an l1 m32) ∧ eq a2 (mu w2 c1) ∧ eq b2 (xb (sr a2 17) (sl a2 15)) ∧ eq k2 (an (mu b2 c2) m32) ∧ eq d2 (xb q2 k2) ∧ eq e2 (xb (sr d2 19) (sl d2 13)) ∧ eq g2 (ad (mu e2 fv) c3) ∧ eq q3 (an g2 m32) ∧ eq w3 (sr l1 32) ∧ eq a3 (mu w3 c1) ∧ eq b3 (xb (sr a3 17) (sl a3 15)) ∧ eq k3 (an (mu b3 c2) m32) ∧ eq d3 (xb q3 k3) ∧ eq e3 (xb (sr d3 19) (sl d3 13)) ∧ eq g3 (ad (mu e3 fv) c3) ∧ eq q4 (an g3 m32) ∧ eq w4 (an l2 m32) ∧ eq a4 (mu w4 c1) ∧ eq b4 (xb (sr a4 17) (sl a4 15)) ∧ eq k4 (an (mu b4 c2) m32) ∧ eq d4 (xb q4 k4) ∧ eq e4 (xb (sr d4 19) (sl d4 13)) ∧ eq g4 (ad (mu e4 fv) c3) ∧ eq q5 (an g4 m32) ∧ eq w5 (sr l2 32) ∧ eq a5 (mu w5 c1) ∧ eq b5 (xb (sr a5 17) (sl a5 15)) ∧ eq k5 (an (mu b5 c2) m32) ∧ eq d5 (xb q5 k5) ∧ eq e5 (xb (sr d5 19) (sl d5 13)) ∧ eq g5 (ad (mu e5 fv) c3) ∧ eq q6 (an g5 m32) ∧ eq w6 (an l3 m32) ∧ eq a6 (mu w6 c1) ∧ eq b6 (xb (sr a6 17) (sl a6 15)) ∧ eq k6 (an (mu b6 c2) m32) ∧ eq d6 (xb q6 k6) ∧ eq e6 (xb (sr d6 19) (sl d6 13)) ∧ eq g6 (ad (mu e6 fv) c3) ∧ eq q7 (an g6 m32) ∧ eq w7 (sr l3 32) ∧ eq a7 (mu w7 c1) ∧ eq b7 (xb (sr a7 17) (sl a7 15)) ∧ eq k7 (an (mu b7 c2) m32) ∧ eq d7 (xb q7 k7) ∧ eq e7 (xb (sr d7 19) (sl d7 13)) ∧ eq g7 (ad (mu e7 fv) c3) ∧ eq q8 (an g7 m32) ∧ eq r0 (xb q8 ct) ∧ eq r1 (xb r0 (sr r0 16)) ∧ eq r2 (an (mu r1 f1) m32) ∧ eq r3 (xb r2 (sr r2 13)) ∧ eq r4 (an (mu r3 f2) m32) ∧ eq dg (xb r4 (sr r4 16))) :
    Eventually (straightlineStep ex)
      (fun s => s.pc = Int64.ofInt ra.signed ∧
        laneAt s.data h 0 l0 ∧ laneAt s.data h 1 l1 ∧ laneAt s.data h 2 l2 ∧ laneAt s.data h 3 l3 ∧ laneAt s.data h 4 seed ∧ laneAt s.data h 5 c1 ∧ laneAt s.data h 6 c2 ∧ laneAt s.data h 7 c3 ∧ laneAt s.data h 8 f1 ∧ laneAt s.data h 9 f2 ∧ laneAt s.data h 10 m32 ∧ laneAt s.data h 11 pk ∧ laneAt s.data h 12 pad ∧ laneAt s.data h 13 dg ∧
        (∀ a, Nat.le 112 (BitVec.sub a h).toNat →
          Mem.loadBytes s.data.dmem a 1 = Mem.loadBytes d.dmem a 1) ∧
        g .X16 s.data.regs = h)
      ⟨d, layout.start⟩ := by
  have hprogList : prog = progList := by
    rw [hprog]
    simp only [hc, hp, hq, he3, ha3, hd3, hxl, hxr, hum, hmd, hmz25,
      hrt, hrg, hsh, hdi]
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
  have hi16 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi17 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi18 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi19 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi20 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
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
  have sp16 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp17 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp18 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp19 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp20 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp21 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp22 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp23 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp24 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp25 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp26 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp27 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp28 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp29 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp30 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp31 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp32 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp33 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp34 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp35 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp36 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp37 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp38 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp39 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp40 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp41 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp42 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp43 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp44 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp45 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp46 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp47 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp48 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp49 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp50 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp51 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp52 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp53 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp54 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp55 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp56 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp57 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp58 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp59 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp60 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp61 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp62 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp63 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp64 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp65 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp66 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp67 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp68 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp69 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp70 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp71 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp72 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hlaneAt] at hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7 hi8 hi9 hi10 hi11 hi12 hi13
  simp only [heq] at hi14 hi15 hi16 hi17 hi18 hi19 hi20
  simp only [heq, hxb, had, hmu, hhi, han, hsl, hsr] at sp0 sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12 sp13 sp14 sp15 sp16 sp17 sp18 sp19 sp20 sp21 sp22 sp23 sp24 sp25 sp26 sp27 sp28 sp29 sp30 sp31 sp32 sp33 sp34 sp35 sp36 sp37 sp38 sp39 sp40 sp41 sp42 sp43 sp44 sp45 sp46 sp47 sp48 sp49 sp50 sp51 sp52 sp53 sp54 sp55 sp56 sp57 sp58 sp59 sp60 sp61 sp62 sp63 sp64 sp65 sp66 sp67 sp68 sp69 sp70 sp71 sp72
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
  refine main_run (ds := (layout progList).program.drop 112)
    (pc := layout.start) (r := fun a => gv a d)
    (m := d.dmem) (st := d.status) (sp := d.regs.SP)
    layout.instrSize hh'
    hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7 hi8 hi9 hi10 hi11 hi12 hi13
    sp0 sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12 sp13 sp14 sp15 sp16 sp17 sp18 sp19 sp20 sp21 sp22 sp23 sp24 sp25 sp26 sp27 sp28 sp29 sp30 sp31 sp32 sp33 sp34 sp35 sp36 sp37 sp38 sp39 sp40 sp41 sp42 sp43 sp44 sp45 sp46 sp47 sp48 sp49 sp50 sp51 sp52 sp53 sp54 sp55 sp56 sp57 sp58 sp59 sp60 sp61 sp62 sp63 sp64 sp65 sp66 sp67 sp68 sp69 sp70 sp71 sp72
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
