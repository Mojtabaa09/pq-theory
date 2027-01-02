import Kraken.AArch64.OmniSemantics
/-!
# Kraken AArch64: straight-line MuseAir v2 Standard exactly-32-byte routine
Slug kraken-aarch64-museair-v2-standard-32byte-correct. MuseAir
v2 Standard (BFast excluded; BFast/128-bit/folded variants and
v0.3, a different algorithm, are not claimed), exactly 32 bytes,
64-bit seed lane, four little-endian u64 lanes l0..l3 (head
l0,l1 = bytes 0..15, tail l2,l3 = bytes 16..31), short path
len <= 32 at len = 32, no tail beyond the four lanes.
ASSUMPTION (stated, width was unstated in the packet): output
width 64, i.e. the hash_short_64 / 64-bit-seed Standard routine;
no 128-bit output is claimed.
Upstream pin: eternal-io/museair master
3f0d8c8f289fac3abb54104c73fdda899b9a1cf3 (museair.cpp "MuseAir
v2", CC0, Standard default, little-endian). Constants
c2..c11 = CONSTANT[2..11] are window inputs pinned by
hypothesis in the root statement; c0/c1/c12 are not in this
path. umul128(a,b) = (lo64(a*b), hi64(a*b)) via MADD-XZR +
UMULH; five umul128 total:
  (a0,b0) = umul128((c2^seed)^32, c3^32); i1 = l0^a0, j1 = l1^b0
  (a1,b1) = umul128((c4^seed)^l2, c5)
  (a2,b2) = umul128((c6^seed)^l3, c7)
  i2 = i1^(a1^b2), j2 = j1^(a2^b1)          (crossed tail)
  (a3,b3) = umul128(i2^c8, j2^c9);  i3 = i2-a3, j3 = j2-b3
  (a4,b4) = umul128(i3^c10, j3^c11); i4 = i3-a4, j4 = j3-b4
  digest = i4^j4                             (Standard subtraction)
Digest stored in the window output lane, framing outside the
144-byte (18-lane) window; the window is wider than the usual
14-lane frame because ten pinned constant lanes plus seed, four
input lanes, k32 = 32, pad and output do not fit 14 lanes.
Validation: published SMHasher3 verification 0x7140CABC
reproduced exactly by the packet model; 32-byte Standard
vectors seed 0: zero32 0xb5b9cc9d70e8f847, bytes 0..31
0x6c7367bd25c629cd, ff32 0x1e706ffb4ea277bd (Muse 7 check
script, re-run Muse 1-side 2027-01-02, exact).
Census PARTIAL (not clearance): authenticated census item (3)
and same-day re-census still owed before packaging, overlap =
STOP; disclose #5523/#5382 and the wyhash/rapidhash lineage in
prior_art at packaging.
Scaffold: komihash routine (gate152, accepted #6835), itself on
t1ha2 gate143 / credited #6696 frame, same Kraken pin
6930e39c710ac5e5307612e985f97520858023ab, widened to an
18-lane window with the s_sub64 step lemma retained; every
identity field replaced from scratch (rule 12), attribution and
wallet fields intentionally absent for Claude to insert.
Zero dependency.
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



theorem s_sub64 (dst a b : XReg) (h : Inv d r m st sp)
    (k : ∀ d', Inv d' (upd r dst (r a - r b)) m st sp →
      run ds d' (pc + .ofNat sz) ret post) :
    run (⟨.instr ⟨.W64, .SUB_s (rg dst) (rg a)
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


theorem lane_out {h : BitVec 64} {i j t : Nat} (hij : i < j) (hj : j < 18)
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


theorem frame_out {h a : BitVec 64} {j : Nat} (hj : j < 18)
    (ha : 144 ≤ (a - h).toNat) :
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
  Mem.storeInt (Mem.storeInt m (h + BitVec.ofNat 64 128) 8 pad.toInt)
    (h + BitVec.ofNat 64 136) 8 dg.toInt

theorem fin_lane12 {m : DataMem} {h pad dg : BitVec 64} :
    Mem.loadBytes (finMem m h pad dg) (h + BitVec.ofNat 64 128) 8 =
      some (Int.toBytes 8 pad.toNat) := by
  apply loadBytes8_of_get? (Int.toBytes_length 8 _)
  intro t ht
  unfold finMem Mem.storeInt
  rw [get?_storeBytes8_out (a := h + BitVec.ofNat 64 136)
    (bs := Int.toBytes 8 dg.toInt) (Int.toBytes_length 8 _)
    (lane_out (i := 16) (j := 17) (by omega) (by omega) ht)]
  rw [get?_storeBytes8_in (Int.toBytes_length 8 _) ht, toBytes_toInt_eq]

theorem fin_lane13 {m : DataMem} {h pad dg : BitVec 64} :
    Mem.loadBytes (finMem m h pad dg) (h + BitVec.ofNat 64 136) 8 =
      some (Int.toBytes 8 dg.toNat) := by
  apply loadBytes8_of_get? (Int.toBytes_length 8 _)
  intro t ht
  unfold finMem Mem.storeInt
  rw [get?_storeBytes8_in (Int.toBytes_length 8 _) ht, toBytes_toInt_eq]


theorem fin_lane_init {m : DataMem} {h pad dg v : BitVec 64} {i : Nat}
    (hi : i < 16)
    (hinit : Mem.loadBytes m (h + BitVec.ofNat 64 (8 * i)) 8 =
      some (Int.toBytes 8 v.toNat)) :
    Mem.loadBytes (finMem m h pad dg) (h + BitVec.ofNat 64 (8 * i)) 8 =
      some (Int.toBytes 8 v.toNat) := by
  apply loadBytes8_of_get? (Int.toBytes_length 8 _)
  intro t ht
  unfold finMem Mem.storeInt
  rw [get?_storeBytes8_out (a := h + BitVec.ofNat 64 136)
    (bs := Int.toBytes 8 dg.toInt) (Int.toBytes_length 8 _)
    (lane_out (i := i) (j := 17) (by omega) (by omega) ht),
    get?_storeBytes8_out (a := h + BitVec.ofNat 64 128)
    (bs := Int.toBytes 8 pad.toInt) (Int.toBytes_length 8 _)
    (lane_out (i := i) (j := 16) (by omega) (by omega) ht)]
  exact get?_of_loadBytes8 hinit ht

theorem fin_frame {m : DataMem} {h pad dg a : BitVec 64}
    (ha : 144 ≤ (a - h).toNat) :
    Mem.loadBytes (finMem m h pad dg) a 1 =
      Mem.loadBytes m a 1 := by
  have hget : (finMem m h pad dg).get? a = m.get? a := by
    unfold finMem Mem.storeInt
    rw [get?_storeBytes8_out (a := h + BitVec.ofNat 64 136)
      (bs := Int.toBytes 8 dg.toInt) (Int.toBytes_length 8 _)
      (frame_out (j := 17) (by omega) ha),
      get?_storeBytes8_out (a := h + BitVec.ofNat 64 128)
      (bs := Int.toBytes 8 pad.toInt) (Int.toBytes_length 8 _)
      (frame_out (j := 16) (by omega) ha)]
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
/-- Whole 44-directive routine. -/
theorem main_run [Labels]
    {h seed l0 l1 l2 l3 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k32 pad out0 t0 u0 a0 b0 i1 j1 t1 a1 b1 t2 a2 b2 i2 j2 t3 u3 a3 b3 i3 j3 t4 u4 a4 b4 i4 j4 dg : BitVec 64}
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
      some (Int.toBytes 8 c2.toNat))
    (h6 : Mem.loadBytes m (h + BitVec.ofNat 64 48) 8 =
      some (Int.toBytes 8 c3.toNat))
    (h7 : Mem.loadBytes m (h + BitVec.ofNat 64 56) 8 =
      some (Int.toBytes 8 c4.toNat))
    (h8 : Mem.loadBytes m (h + BitVec.ofNat 64 64) 8 =
      some (Int.toBytes 8 c5.toNat))
    (h9 : Mem.loadBytes m (h + BitVec.ofNat 64 72) 8 =
      some (Int.toBytes 8 c6.toNat))
    (h10 : Mem.loadBytes m (h + BitVec.ofNat 64 80) 8 =
      some (Int.toBytes 8 c7.toNat))
    (h11 : Mem.loadBytes m (h + BitVec.ofNat 64 88) 8 =
      some (Int.toBytes 8 c8.toNat))
    (h12 : Mem.loadBytes m (h + BitVec.ofNat 64 96) 8 =
      some (Int.toBytes 8 c9.toNat))
    (h13 : Mem.loadBytes m (h + BitVec.ofNat 64 104) 8 =
      some (Int.toBytes 8 c10.toNat))
    (h14 : Mem.loadBytes m (h + BitVec.ofNat 64 112) 8 =
      some (Int.toBytes 8 c11.toNat))
    (h15 : Mem.loadBytes m (h + BitVec.ofNat 64 120) 8 =
      some (Int.toBytes 8 k32.toNat))
    (h16 : Mem.loadBytes m (h + BitVec.ofNat 64 128) 8 =
      some (Int.toBytes 8 pad.toNat))
    (h17 : Mem.loadBytes m (h + BitVec.ofNat 64 136) 8 =
      some (Int.toBytes 8 out0.toNat))
    (sp_t0 : t0 = (c2 ^^^ seed) ^^^ k32)
    (sp_u0 : u0 = c3 ^^^ k32)
    (sp_a0 : a0 = t0 * u0)
    (sp_b0 : b0 = (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) (t0.unsigned * u0.unsigned)).extractLsb' RegWidth.W64.bits RegWidth.W64.bits)
    (sp_i1 : i1 = l0 ^^^ a0)
    (sp_j1 : j1 = l1 ^^^ b0)
    (sp_t1 : t1 = (c4 ^^^ seed) ^^^ l2)
    (sp_a1 : a1 = t1 * c5)
    (sp_b1 : b1 = (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) (t1.unsigned * c5.unsigned)).extractLsb' RegWidth.W64.bits RegWidth.W64.bits)
    (sp_t2 : t2 = (c6 ^^^ seed) ^^^ l3)
    (sp_a2 : a2 = t2 * c7)
    (sp_b2 : b2 = (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) (t2.unsigned * c7.unsigned)).extractLsb' RegWidth.W64.bits RegWidth.W64.bits)
    (sp_i2 : i2 = i1 ^^^ (a1 ^^^ b2))
    (sp_j2 : j2 = j1 ^^^ (a2 ^^^ b1))
    (sp_t3 : t3 = i2 ^^^ c8)
    (sp_u3 : u3 = j2 ^^^ c9)
    (sp_a3 : a3 = t3 * u3)
    (sp_b3 : b3 = (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) (t3.unsigned * u3.unsigned)).extractLsb' RegWidth.W64.bits RegWidth.W64.bits)
    (sp_i3 : i3 = i2 - a3)
    (sp_j3 : j3 = j2 - b3)
    (sp_t4 : t4 = i3 ^^^ c10)
    (sp_u4 : u4 = j3 ^^^ c11)
    (sp_a4 : a4 = t4 * u4)
    (sp_b4 : b4 = (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) (t4.unsigned * u4.unsigned)).extractLsb' RegWidth.W64.bits RegWidth.W64.bits)
    (sp_i4 : i4 = i3 - a4)
    (sp_j4 : j4 = j3 - b4)
    (sp_dg : dg = i4 ^^^ j4)
    (hcur0 : Inv d r m st sp)
    (cont : ∀ d' r', Inv d' r' (finMem m h pad dg) st sp → r' .X16 = h →
      (ret (Int64.ofInt (r .X30).signed) d').All post) :
    run (⟨.instr ⟨.W64, .LDP (rg .X9) (rg .X10) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 0), index := none } }⟩, szs 0⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X11) (rg .X12) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 16), index := none } }⟩, szs 1⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X13) (rg .X14) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 32), index := none } }⟩, szs 2⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X15) (rg .X17) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 48), index := none } }⟩, szs 3⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X18) (rg .X19) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 64), index := none } }⟩, szs 4⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X20) (rg .X21) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 80), index := none } }⟩, szs 5⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X26) (rg .X27) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, szs 6⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X28) (rg .X29) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 112), index := none } }⟩, szs 7⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X22) (rg .X23) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 128), index := none } }⟩, szs 8⟩ ::
      ⟨.instr ⟨.W64, .MOVZ (rg .X25) (.int64 (Int64.ofNat 0)) .LSL0⟩, szs 9⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X14) { reg := rg .X9, amount := 0, shift := .LSL }⟩, szs 10⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X8) { reg := rg .X29, amount := 0, shift := .LSL }⟩, szs 11⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X7) (rg .X15) { reg := rg .X29, amount := 0, shift := .LSL }⟩, szs 12⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X7) (rg .X25)⟩, szs 13⟩ ::
      ⟨.instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X7)⟩, szs 14⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X10) { reg := rg .X6, amount := 0, shift := .LSL }⟩, szs 15⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X23) (rg .X11) { reg := rg .X5, amount := 0, shift := .LSL }⟩, szs 16⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X17) { reg := rg .X9, amount := 0, shift := .LSL }⟩, szs 17⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X8) { reg := rg .X12, amount := 0, shift := .LSL }⟩, szs 18⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X18) (rg .X25)⟩, szs 19⟩ ::
      ⟨.instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X18)⟩, szs 20⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X19) { reg := rg .X9, amount := 0, shift := .LSL }⟩, szs 21⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X8) { reg := rg .X13, amount := 0, shift := .LSL }⟩, szs 22⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X4) (rg .X8) (rg .X20) (rg .X25)⟩, szs 23⟩ ::
      ⟨.instr ⟨.W64, .UMULH (rg .X3) (rg .X8) (rg .X20)⟩, szs 24⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X6) { reg := rg .X3, amount := 0, shift := .LSL }⟩, szs 25⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X8, amount := 0, shift := .LSL }⟩, szs 26⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X4) { reg := rg .X5, amount := 0, shift := .LSL }⟩, szs 27⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X23) (rg .X23) { reg := rg .X8, amount := 0, shift := .LSL }⟩, szs 28⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X24) { reg := rg .X21, amount := 0, shift := .LSL }⟩, szs 29⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X7) (rg .X23) { reg := rg .X26, amount := 0, shift := .LSL }⟩, szs 30⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X7) (rg .X25)⟩, szs 31⟩ ::
      ⟨.instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X7)⟩, szs 32⟩ ::
      ⟨.instr ⟨.W64, .SUB_s (rg .X24) (rg .X24) { reg := rg .X6, amount := 0, shift := .LSL }⟩, szs 33⟩ ::
      ⟨.instr ⟨.W64, .SUB_s (rg .X23) (rg .X23) { reg := rg .X5, amount := 0, shift := .LSL }⟩, szs 34⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, szs 35⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X7) (rg .X23) { reg := rg .X28, amount := 0, shift := .LSL }⟩, szs 36⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X7) (rg .X25)⟩, szs 37⟩ ::
      ⟨.instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X7)⟩, szs 38⟩ ::
      ⟨.instr ⟨.W64, .SUB_s (rg .X24) (rg .X24) { reg := rg .X6, amount := 0, shift := .LSL }⟩, szs 39⟩ ::
      ⟨.instr ⟨.W64, .SUB_s (rg .X23) (rg .X23) { reg := rg .X5, amount := 0, shift := .LSL }⟩, szs 40⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X23, amount := 0, shift := .LSL }⟩, szs 41⟩ ::
      ⟨.instr ⟨.W64, .STP (rg .X22) (rg .X24) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 128), index := none } }⟩, szs 42⟩ ::
      ⟨.instr ⟨.W64, .RET .X30⟩, szs 43⟩ ::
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
  refine s_ldp .X13 .X14 .X16 32 (by omega) l3 c2 hcur2 ?_ ?_ ?_
  · simpa [upd, hh] using h4
  · simpa [upd, hh] using h5
  intro d3 hcur3
  obtain ⟨v4, v5, hcur3, hv4, hv5⟩ : ∃ v w, Inv d3 (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v) .X14 w) m st sp ∧ v = l3 ∧ w = c2 := ⟨_, _, hcur3, rfl, rfl⟩
  refine s_ldp .X15 .X17 .X16 48 (by omega) c3 c4 hcur3 ?_ ?_ ?_
  · simpa [upd, hh] using h6
  · simpa [upd, hh] using h7
  intro d4 hcur4
  obtain ⟨v6, v7, hcur4, hv6, hv7⟩ : ∃ v w, Inv d4 (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v) .X17 w) m st sp ∧ v = c3 ∧ w = c4 := ⟨_, _, hcur4, rfl, rfl⟩
  refine s_ldp .X18 .X19 .X16 64 (by omega) c5 c6 hcur4 ?_ ?_ ?_
  · simpa [upd, hh] using h8
  · simpa [upd, hh] using h9
  intro d5 hcur5
  obtain ⟨v8, v9, hcur5, hv8, hv9⟩ : ∃ v w, Inv d5 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v) .X19 w) m st sp ∧ v = c5 ∧ w = c6 := ⟨_, _, hcur5, rfl, rfl⟩
  refine s_ldp .X20 .X21 .X16 80 (by omega) c7 c8 hcur5 ?_ ?_ ?_
  · simpa [upd, hh] using h10
  · simpa [upd, hh] using h11
  intro d6 hcur6
  obtain ⟨v10, v11, hcur6, hv10, hv11⟩ : ∃ v w, Inv d6 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v) .X21 w) m st sp ∧ v = c7 ∧ w = c8 := ⟨_, _, hcur6, rfl, rfl⟩
  refine s_ldp .X26 .X27 .X16 96 (by omega) c9 c10 hcur6 ?_ ?_ ?_
  · simpa [upd, hh] using h12
  · simpa [upd, hh] using h13
  intro d7 hcur7
  obtain ⟨v12, v13, hcur7, hv12, hv13⟩ : ∃ v w, Inv d7 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v) .X27 w) m st sp ∧ v = c9 ∧ w = c10 := ⟨_, _, hcur7, rfl, rfl⟩
  refine s_ldp .X28 .X29 .X16 112 (by omega) c11 k32 hcur7 ?_ ?_ ?_
  · simpa [upd, hh] using h14
  · simpa [upd, hh] using h15
  intro d8 hcur8
  obtain ⟨v14, v15, hcur8, hv14, hv15⟩ : ∃ v w, Inv d8 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v) .X29 w) m st sp ∧ v = c11 ∧ w = k32 := ⟨_, _, hcur8, rfl, rfl⟩
  refine s_ldp .X22 .X23 .X16 128 (by omega) pad out0 hcur8 ?_ ?_ ?_
  · simpa [upd, hh] using h16
  · simpa [upd, hh] using h17
  intro d9 hcur9
  obtain ⟨v16, v17, hcur9, hv16, hv17⟩ : ∃ v w, Inv d9 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v) .X23 w) m st sp ∧ v = pad ∧ w = out0 := ⟨_, _, hcur9, rfl, rfl⟩
  refine s_movz .X25 0 (by omega) hcur9 ?_
  intro d10 hcur10
  obtain ⟨v18, hcur10, hv18⟩ : ∃ v, Inv d10 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v) m st sp ∧ v = BitVec.ofNat 64 0 := ⟨_, hcur10, rfl⟩
  refine s_eor .X8 .X14 .X9 hcur10 ?_
  intro d11 hcur11
  obtain ⟨v19, hcur11, hv19⟩ : ∃ v, Inv d11 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v) m st sp ∧ v = (v5 ^^^ v0) := ⟨_, hcur11, rfl⟩
  refine s_eor .X8 .X8 .X29 hcur11 ?_
  intro d12 hcur12
  obtain ⟨v20, hcur12, hv20⟩ : ∃ v, Inv d12 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v) m st sp ∧ v = (v19 ^^^ v15) := ⟨_, hcur12, rfl⟩
  refine s_eor .X7 .X15 .X29 hcur12 ?_
  intro d13 hcur13
  obtain ⟨v21, hcur13, hv21⟩ : ∃ v, Inv d13 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v) m st sp ∧ v = (v6 ^^^ v15) := ⟨_, hcur13, rfl⟩
  refine s_madd .X6 .X8 .X7 .X25 hcur13 ?_
  intro d14 hcur14
  obtain ⟨v22, hcur14, hv22⟩ : ∃ v, Inv d14 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v) m st sp ∧ v = (v20 * v21 + v18) := ⟨_, hcur14, rfl⟩
  refine s_umulh .X5 .X8 .X7 hcur14 ?_
  intro d15 hcur15
  obtain ⟨v23, hcur15, hv23⟩ : ∃ v, Inv d15 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v) m st sp ∧ v = (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) (v20.unsigned * v21.unsigned)).extractLsb' RegWidth.W64.bits RegWidth.W64.bits := ⟨_, hcur15, rfl⟩
  refine s_eor .X24 .X10 .X6 hcur15 ?_
  intro d16 hcur16
  obtain ⟨v24, hcur16, hv24⟩ : ∃ v, Inv d16 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v) m st sp ∧ v = (v1 ^^^ v22) := ⟨_, hcur16, rfl⟩
  refine s_eor .X23 .X11 .X5 hcur16 ?_
  intro d17 hcur17
  obtain ⟨v25, hcur17, hv25⟩ : ∃ v, Inv d17 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v) m st sp ∧ v = (v2 ^^^ v23) := ⟨_, hcur17, rfl⟩
  have c_i1 : v24 = i1 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv19, hv20, hv21, hv22, hv23, hv24, hv25, sp_t0, sp_u0, sp_a0, sp_b0, sp_i1, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  have c_j1 : v25 = j1 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv19, hv20, hv21, hv22, hv23, hv24, hv25, c_i1, sp_t0, sp_u0, sp_a0, sp_b0, sp_i1, sp_j1, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor .X8 .X17 .X9 hcur17 ?_
  intro d18 hcur18
  obtain ⟨v26, hcur18, hv26⟩ : ∃ v, Inv d18 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v) m st sp ∧ v = (v7 ^^^ v0) := ⟨_, hcur18, rfl⟩
  refine s_eor .X8 .X8 .X12 hcur18 ?_
  intro d19 hcur19
  obtain ⟨v27, hcur19, hv27⟩ : ∃ v, Inv d19 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v) m st sp ∧ v = (v26 ^^^ v3) := ⟨_, hcur19, rfl⟩
  refine s_madd .X6 .X8 .X18 .X25 hcur19 ?_
  intro d20 hcur20
  obtain ⟨v28, hcur20, hv28⟩ : ∃ v, Inv d20 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v) m st sp ∧ v = (v27 * v8 + v18) := ⟨_, hcur20, rfl⟩
  refine s_umulh .X5 .X8 .X18 hcur20 ?_
  intro d21 hcur21
  obtain ⟨v29, hcur21, hv29⟩ : ∃ v, Inv d21 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v) m st sp ∧ v = (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) (v27.unsigned * v8.unsigned)).extractLsb' RegWidth.W64.bits RegWidth.W64.bits := ⟨_, hcur21, rfl⟩
  refine s_eor .X8 .X19 .X9 hcur21 ?_
  intro d22 hcur22
  obtain ⟨v30, hcur22, hv30⟩ : ∃ v, Inv d22 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v) m st sp ∧ v = (v9 ^^^ v0) := ⟨_, hcur22, rfl⟩
  refine s_eor .X8 .X8 .X13 hcur22 ?_
  intro d23 hcur23
  obtain ⟨v31, hcur23, hv31⟩ : ∃ v, Inv d23 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v) m st sp ∧ v = (v30 ^^^ v4) := ⟨_, hcur23, rfl⟩
  refine s_madd .X4 .X8 .X20 .X25 hcur23 ?_
  intro d24 hcur24
  obtain ⟨v32, hcur24, hv32⟩ : ∃ v, Inv d24 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v) m st sp ∧ v = (v31 * v10 + v18) := ⟨_, hcur24, rfl⟩
  refine s_umulh .X3 .X8 .X20 hcur24 ?_
  intro d25 hcur25
  obtain ⟨v33, hcur25, hv33⟩ : ∃ v, Inv d25 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v) m st sp ∧ v = (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) (v31.unsigned * v10.unsigned)).extractLsb' RegWidth.W64.bits RegWidth.W64.bits := ⟨_, hcur25, rfl⟩
  refine s_eor .X8 .X6 .X3 hcur25 ?_
  intro d26 hcur26
  obtain ⟨v34, hcur26, hv34⟩ : ∃ v, Inv d26 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v) m st sp ∧ v = (v28 ^^^ v33) := ⟨_, hcur26, rfl⟩
  refine s_eor .X24 .X24 .X8 hcur26 ?_
  intro d27 hcur27
  obtain ⟨v35, hcur27, hv35⟩ : ∃ v, Inv d27 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v) m st sp ∧ v = (v24 ^^^ v34) := ⟨_, hcur27, rfl⟩
  refine s_eor .X8 .X4 .X5 hcur27 ?_
  intro d28 hcur28
  obtain ⟨v36, hcur28, hv36⟩ : ∃ v, Inv d28 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v) m st sp ∧ v = (v32 ^^^ v29) := ⟨_, hcur28, rfl⟩
  refine s_eor .X23 .X23 .X8 hcur28 ?_
  intro d29 hcur29
  obtain ⟨v37, hcur29, hv37⟩ : ∃ v, Inv d29 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v) m st sp ∧ v = (v25 ^^^ v36) := ⟨_, hcur29, rfl⟩
  have c_i2 : v35 = i2 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv26, hv27, hv28, hv29, hv30, hv31, hv32, hv33, hv34, hv35, hv36, hv37, c_i1, c_j1, sp_t1, sp_a1, sp_b1, sp_t2, sp_a2, sp_b2, sp_i2, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  have c_j2 : v37 = j2 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv26, hv27, hv28, hv29, hv30, hv31, hv32, hv33, hv34, hv35, hv36, hv37, c_i1, c_j1, c_i2, sp_t1, sp_a1, sp_b1, sp_t2, sp_a2, sp_b2, sp_i2, sp_j2, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor .X8 .X24 .X21 hcur29 ?_
  intro d30 hcur30
  obtain ⟨v38, hcur30, hv38⟩ : ∃ v, Inv d30 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v) m st sp ∧ v = (v35 ^^^ v11) := ⟨_, hcur30, rfl⟩
  refine s_eor .X7 .X23 .X26 hcur30 ?_
  intro d31 hcur31
  obtain ⟨v39, hcur31, hv39⟩ : ∃ v, Inv d31 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v) m st sp ∧ v = (v37 ^^^ v12) := ⟨_, hcur31, rfl⟩
  refine s_madd .X6 .X8 .X7 .X25 hcur31 ?_
  intro d32 hcur32
  obtain ⟨v40, hcur32, hv40⟩ : ∃ v, Inv d32 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v) m st sp ∧ v = (v38 * v39 + v18) := ⟨_, hcur32, rfl⟩
  refine s_umulh .X5 .X8 .X7 hcur32 ?_
  intro d33 hcur33
  obtain ⟨v41, hcur33, hv41⟩ : ∃ v, Inv d33 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v) m st sp ∧ v = (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) (v38.unsigned * v39.unsigned)).extractLsb' RegWidth.W64.bits RegWidth.W64.bits := ⟨_, hcur33, rfl⟩
  refine s_sub64 .X24 .X24 .X6 hcur33 ?_
  intro d34 hcur34
  obtain ⟨v42, hcur34, hv42⟩ : ∃ v, Inv d34 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v41) .X24 v) m st sp ∧ v = (v35 - v40) := ⟨_, hcur34, rfl⟩
  refine s_sub64 .X23 .X23 .X5 hcur34 ?_
  intro d35 hcur35
  obtain ⟨v43, hcur35, hv43⟩ : ∃ v, Inv d35 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v41) .X24 v42) .X23 v) m st sp ∧ v = (v37 - v41) := ⟨_, hcur35, rfl⟩
  have c_i3 : v42 = i3 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv38, hv39, hv40, hv41, hv42, hv43, c_i1, c_j1, c_i2, c_j2, sp_t3, sp_u3, sp_a3, sp_b3, sp_i3, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  have c_j3 : v43 = j3 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv38, hv39, hv40, hv41, hv42, hv43, c_i1, c_j1, c_i2, c_j2, c_i3, sp_t3, sp_u3, sp_a3, sp_b3, sp_i3, sp_j3, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor .X8 .X24 .X27 hcur35 ?_
  intro d36 hcur36
  obtain ⟨v44, hcur36, hv44⟩ : ∃ v, Inv d36 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v41) .X24 v42) .X23 v43) .X8 v) m st sp ∧ v = (v42 ^^^ v13) := ⟨_, hcur36, rfl⟩
  refine s_eor .X7 .X23 .X28 hcur36 ?_
  intro d37 hcur37
  obtain ⟨v45, hcur37, hv45⟩ : ∃ v, Inv d37 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v41) .X24 v42) .X23 v43) .X8 v44) .X7 v) m st sp ∧ v = (v43 ^^^ v14) := ⟨_, hcur37, rfl⟩
  refine s_madd .X6 .X8 .X7 .X25 hcur37 ?_
  intro d38 hcur38
  obtain ⟨v46, hcur38, hv46⟩ : ∃ v, Inv d38 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v41) .X24 v42) .X23 v43) .X8 v44) .X7 v45) .X6 v) m st sp ∧ v = (v44 * v45 + v18) := ⟨_, hcur38, rfl⟩
  refine s_umulh .X5 .X8 .X7 hcur38 ?_
  intro d39 hcur39
  obtain ⟨v47, hcur39, hv47⟩ : ∃ v, Inv d39 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v41) .X24 v42) .X23 v43) .X8 v44) .X7 v45) .X6 v46) .X5 v) m st sp ∧ v = (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) (v44.unsigned * v45.unsigned)).extractLsb' RegWidth.W64.bits RegWidth.W64.bits := ⟨_, hcur39, rfl⟩
  refine s_sub64 .X24 .X24 .X6 hcur39 ?_
  intro d40 hcur40
  obtain ⟨v48, hcur40, hv48⟩ : ∃ v, Inv d40 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v41) .X24 v42) .X23 v43) .X8 v44) .X7 v45) .X6 v46) .X5 v47) .X24 v) m st sp ∧ v = (v42 - v46) := ⟨_, hcur40, rfl⟩
  refine s_sub64 .X23 .X23 .X5 hcur40 ?_
  intro d41 hcur41
  obtain ⟨v49, hcur41, hv49⟩ : ∃ v, Inv d41 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v41) .X24 v42) .X23 v43) .X8 v44) .X7 v45) .X6 v46) .X5 v47) .X24 v48) .X23 v) m st sp ∧ v = (v43 - v47) := ⟨_, hcur41, rfl⟩
  have c_i4 : v48 = i4 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv44, hv45, hv46, hv47, hv48, hv49, c_i1, c_j1, c_i2, c_j2, c_i3, c_j3, sp_t4, sp_u4, sp_a4, sp_b4, sp_i4, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  have c_j4 : v49 = j4 := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv44, hv45, hv46, hv47, hv48, hv49, c_i1, c_j1, c_i2, c_j2, c_i3, c_j3, c_i4, sp_t4, sp_u4, sp_a4, sp_b4, sp_i4, sp_j4, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  refine s_eor .X24 .X24 .X23 hcur41 ?_
  intro d42 hcur42
  obtain ⟨v50, hcur42, hv50⟩ : ∃ v, Inv d42 (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v41) .X24 v42) .X23 v43) .X8 v44) .X7 v45) .X6 v46) .X5 v47) .X24 v48) .X23 v49) .X24 v) m st sp ∧ v = (v48 ^^^ v49) := ⟨_, hcur42, rfl⟩
  have c_dg : v50 = dg := by
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv50, c_i1, c_j1, c_i2, c_j2, c_i3, c_j3, c_i4, c_j4, sp_dg, BitVec.add_zero, BitVec.zero_add, BitVec.xor_zero, BitVec.zero_xor]
  have hR16 : (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v41) .X24 v42) .X23 v43) .X8 v44) .X7 v45) .X6 v46) .X5 v47) .X24 v48) .X23 v49) .X24 v50) .X16 = h := by rw [upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _]; exact hh
  have hR22 : (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v41) .X24 v42) .X23 v43) .X8 v44) .X7 v45) .X6 v46) .X5 v47) .X24 v48) .X23 v49) .X24 v50) .X22 = v16 := by rw [upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_ne _ (by decide) _, upd_self]
  have hR24 : (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (r) .X9 v0) .X10 v1) .X11 v2) .X12 v3) .X13 v4) .X14 v5) .X15 v6) .X17 v7) .X18 v8) .X19 v9) .X20 v10) .X21 v11) .X26 v12) .X27 v13) .X28 v14) .X29 v15) .X22 v16) .X23 v17) .X25 v18) .X8 v19) .X8 v20) .X7 v21) .X6 v22) .X5 v23) .X24 v24) .X23 v25) .X8 v26) .X8 v27) .X6 v28) .X5 v29) .X8 v30) .X8 v31) .X4 v32) .X3 v33) .X8 v34) .X24 v35) .X8 v36) .X23 v37) .X8 v38) .X7 v39) .X6 v40) .X5 v41) .X24 v42) .X23 v43) .X8 v44) .X7 v45) .X6 v46) .X5 v47) .X24 v48) .X23 v49) .X24 v50) .X24 = v50 := upd_self _ _ _
  refine s_stp .X22 .X24 .X16 128 (by omega) hcur42 ?_ ?_ ?_
  · rw [hR16]; exact loadInt_exists_of_mapped (mapped_of_lane (j := 16) (v := pad) h16)
  · rw [hR16, hR22, hv16]; exact loadInt_exists_of_mapped (mapped_storeInt (a := h + BitVec.ofNat 64 136) (a' := h + BitVec.ofNat 64 128) (v := pad.toInt) (mapped_of_lane (j := 17) (v := out0) h17))
  intro d43 hcur43
  refine s_ret hcur43 ?_
  intro d44 hcur44
  refine cont d44 _ ⟨hcur44.regs, ?_, hcur44.status, hcur44.sp_eq⟩ ?_
  · rw [hcur44.dmem, hR16, hR22, hR24, hv16, c_dg]
    rfl
  · exact hR16

def progList : Program :=
  [.instr ⟨.W64, .LDP (rg .X9) (rg .X10) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 0), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X11) (rg .X12) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 16), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X13) (rg .X14) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 32), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X15) (rg .X17) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 48), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X18) (rg .X19) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 64), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X20) (rg .X21) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 80), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X26) (rg .X27) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X28) (rg .X29) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 112), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X22) (rg .X23) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 128), index := none } }⟩, .instr ⟨.W64, .MOVZ (rg .X25) (.int64 (Int64.ofNat 0)) .LSL0⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X14) { reg := rg .X9, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X8) { reg := rg .X29, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X7) (rg .X15) { reg := rg .X29, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X7) (rg .X25)⟩, .instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X7)⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X10) { reg := rg .X6, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X23) (rg .X11) { reg := rg .X5, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X17) { reg := rg .X9, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X8) { reg := rg .X12, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X18) (rg .X25)⟩, .instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X18)⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X19) { reg := rg .X9, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X8) { reg := rg .X13, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X4) (rg .X8) (rg .X20) (rg .X25)⟩, .instr ⟨.W64, .UMULH (rg .X3) (rg .X8) (rg .X20)⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X6) { reg := rg .X3, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X8, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X4) { reg := rg .X5, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X23) (rg .X23) { reg := rg .X8, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X24) { reg := rg .X21, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X7) (rg .X23) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X7) (rg .X25)⟩, .instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X7)⟩, .instr ⟨.W64, .SUB_s (rg .X24) (rg .X24) { reg := rg .X6, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .SUB_s (rg .X23) (rg .X23) { reg := rg .X5, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X7) (rg .X23) { reg := rg .X28, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X7) (rg .X25)⟩, .instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X7)⟩, .instr ⟨.W64, .SUB_s (rg .X24) (rg .X24) { reg := rg .X6, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .SUB_s (rg .X23) (rg .X23) { reg := rg .X5, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X23, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .STP (rg .X22) (rg .X24) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 128), index := none } }⟩, .instr ⟨.W64, .RET .X30⟩]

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
      ⟨.instr ⟨.W64, .LDP (rg .X26) (rg .X27) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, layout.instrSize 6⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X28) (rg .X29) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 112), index := none } }⟩, layout.instrSize 7⟩ ::
      ⟨.instr ⟨.W64, .LDP (rg .X22) (rg .X23) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 128), index := none } }⟩, layout.instrSize 8⟩ ::
      ⟨.instr ⟨.W64, .MOVZ (rg .X25) (.int64 (Int64.ofNat 0)) .LSL0⟩, layout.instrSize 9⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X14) { reg := rg .X9, amount := 0, shift := .LSL }⟩, layout.instrSize 10⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X8) { reg := rg .X29, amount := 0, shift := .LSL }⟩, layout.instrSize 11⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X7) (rg .X15) { reg := rg .X29, amount := 0, shift := .LSL }⟩, layout.instrSize 12⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X7) (rg .X25)⟩, layout.instrSize 13⟩ ::
      ⟨.instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X7)⟩, layout.instrSize 14⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X10) { reg := rg .X6, amount := 0, shift := .LSL }⟩, layout.instrSize 15⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X23) (rg .X11) { reg := rg .X5, amount := 0, shift := .LSL }⟩, layout.instrSize 16⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X17) { reg := rg .X9, amount := 0, shift := .LSL }⟩, layout.instrSize 17⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X8) { reg := rg .X12, amount := 0, shift := .LSL }⟩, layout.instrSize 18⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X18) (rg .X25)⟩, layout.instrSize 19⟩ ::
      ⟨.instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X18)⟩, layout.instrSize 20⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X19) { reg := rg .X9, amount := 0, shift := .LSL }⟩, layout.instrSize 21⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X8) { reg := rg .X13, amount := 0, shift := .LSL }⟩, layout.instrSize 22⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X4) (rg .X8) (rg .X20) (rg .X25)⟩, layout.instrSize 23⟩ ::
      ⟨.instr ⟨.W64, .UMULH (rg .X3) (rg .X8) (rg .X20)⟩, layout.instrSize 24⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X6) { reg := rg .X3, amount := 0, shift := .LSL }⟩, layout.instrSize 25⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X8, amount := 0, shift := .LSL }⟩, layout.instrSize 26⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X4) { reg := rg .X5, amount := 0, shift := .LSL }⟩, layout.instrSize 27⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X23) (rg .X23) { reg := rg .X8, amount := 0, shift := .LSL }⟩, layout.instrSize 28⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X24) { reg := rg .X21, amount := 0, shift := .LSL }⟩, layout.instrSize 29⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X7) (rg .X23) { reg := rg .X26, amount := 0, shift := .LSL }⟩, layout.instrSize 30⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X7) (rg .X25)⟩, layout.instrSize 31⟩ ::
      ⟨.instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X7)⟩, layout.instrSize 32⟩ ::
      ⟨.instr ⟨.W64, .SUB_s (rg .X24) (rg .X24) { reg := rg .X6, amount := 0, shift := .LSL }⟩, layout.instrSize 33⟩ ::
      ⟨.instr ⟨.W64, .SUB_s (rg .X23) (rg .X23) { reg := rg .X5, amount := 0, shift := .LSL }⟩, layout.instrSize 34⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X8) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, layout.instrSize 35⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X7) (rg .X23) { reg := rg .X28, amount := 0, shift := .LSL }⟩, layout.instrSize 36⟩ ::
      ⟨.instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X7) (rg .X25)⟩, layout.instrSize 37⟩ ::
      ⟨.instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X7)⟩, layout.instrSize 38⟩ ::
      ⟨.instr ⟨.W64, .SUB_s (rg .X24) (rg .X24) { reg := rg .X6, amount := 0, shift := .LSL }⟩, layout.instrSize 39⟩ ::
      ⟨.instr ⟨.W64, .SUB_s (rg .X23) (rg .X23) { reg := rg .X5, amount := 0, shift := .LSL }⟩, layout.instrSize 40⟩ ::
      ⟨.instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X23, amount := 0, shift := .LSL }⟩, layout.instrSize 41⟩ ::
      ⟨.instr ⟨.W64, .STP (rg .X22) (rg .X24) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 128), index := none } }⟩, layout.instrSize 42⟩ ::
      ⟨.instr ⟨.W64, .RET .X30⟩, layout.instrSize 43⟩ ::
      (layout progList).program.drop 44 := by
  letI := ex.labels
  have hstart : layout.start = ex.addrOf 0 := by
    rw [hex]; exact (layout progList).addrOf_zero.symm
  have hsplit : progList = [.instr ⟨.W64, .LDP (rg .X9) (rg .X10) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 0), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X11) (rg .X12) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 16), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X13) (rg .X14) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 32), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X15) (rg .X17) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 48), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X18) (rg .X19) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 64), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X20) (rg .X21) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 80), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X26) (rg .X27) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 96), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X28) (rg .X29) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 112), index := none } }⟩, .instr ⟨.W64, .LDP (rg .X22) (rg .X23) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 128), index := none } }⟩, .instr ⟨.W64, .MOVZ (rg .X25) (.int64 (Int64.ofNat 0)) .LSL0⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X14) { reg := rg .X9, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X8) { reg := rg .X29, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X7) (rg .X15) { reg := rg .X29, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X7) (rg .X25)⟩, .instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X7)⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X10) { reg := rg .X6, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X23) (rg .X11) { reg := rg .X5, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X17) { reg := rg .X9, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X8) { reg := rg .X12, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X18) (rg .X25)⟩, .instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X18)⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X19) { reg := rg .X9, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X8) { reg := rg .X13, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X4) (rg .X8) (rg .X20) (rg .X25)⟩, .instr ⟨.W64, .UMULH (rg .X3) (rg .X8) (rg .X20)⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X6) { reg := rg .X3, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X8, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X4) { reg := rg .X5, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X23) (rg .X23) { reg := rg .X8, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X24) { reg := rg .X21, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X7) (rg .X23) { reg := rg .X26, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X7) (rg .X25)⟩, .instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X7)⟩, .instr ⟨.W64, .SUB_s (rg .X24) (rg .X24) { reg := rg .X6, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .SUB_s (rg .X23) (rg .X23) { reg := rg .X5, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X8) (rg .X24) { reg := rg .X27, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X7) (rg .X23) { reg := rg .X28, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .MADD (rg .X6) (rg .X8) (rg .X7) (rg .X25)⟩, .instr ⟨.W64, .UMULH (rg .X5) (rg .X8) (rg .X7)⟩, .instr ⟨.W64, .SUB_s (rg .X24) (rg .X24) { reg := rg .X6, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .SUB_s (rg .X23) (rg .X23) { reg := rg .X5, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .EOR_s (rg .X24) (rg .X24) { reg := rg .X23, amount := 0, shift := .LSL }⟩, .instr ⟨.W64, .STP (rg .X22) (rg .X24) { base := ((.X16 : RegOrSp .W64)), off := .imm { imm := .int64 (Int64.ofNat 128), index := none } }⟩, .instr ⟨.W64, .RET .X30⟩] ++ progList.drop 44 := rfl
  rw [hstart, directivesFrom_addrOf
    (fun k hk => absurd hk (Nat.not_lt_zero k))]
  rw [layout_program_mapIdx, drop_mapIdx']
  generalize hds : (progList.drop 44).mapIdx (fun i d =>
      (⟨d, layout.size d (i + 44)⟩ : Kraken.Sized Directive)) = ds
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
    (xb ad mu hi an sb : BitVec 64 → BitVec 64 → BitVec 64)
    (hxb : ∀ a b, xb a b = BitVec.xor a b)
    (had : ∀ a b, ad a b = a + b)
    (hmu : ∀ a b, mu a b = BitVec.mul a b)
    (hhi : ∀ a b, hi a b = (BitVec.ofInt
      (RegWidth.W64.bits + RegWidth.W64.bits)
      (a.unsigned * b.unsigned)).extractLsb'
      RegWidth.W64.bits RegWidth.W64.bits)
    (han : ∀ a b, an a b = BitVec.and a b)
    (hsb : ∀ a b, sb a b = a - b)
    (sl sr : BitVec 64 → Nat → BitVec 64)
    (hsl : ∀ a n, sl a n = a <<< n)
    (hsr : ∀ a n, sr a n = BitVec.ushiftRight a n)
    (e3 a3 d3 s3 : XReg → XReg → XReg → Directive)
    (he3 : ∀ a b d, e3 a b d = di (.EOR_s (rg64 a) (rg64 b) (sh d)))
    (ha3 : ∀ a b d, a3 a b d = di (.ADD_s (rg64 a) (rg64 b) (sh d)))
    (hd3 : ∀ a b d, d3 a b d = di (.AND_s (rg64 a) (rg64 b) (sh d)))
    (hs3 : ∀ a b d, s3 a b d = di (.SUB_s (rg64 a) (rg64 b) (sh d)))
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
    (hprog : prog = (c (p 0 .X9 .X10 .X16) (c (p 16 .X11 .X12 .X16) (c (p 32 .X13 .X14 .X16) (c (p 48 .X15 .X17 .X16) (c (p 64 .X18 .X19 .X16) (c (p 80 .X20 .X21 .X16) (c (p 96 .X26 .X27 .X16) (c (p 112 .X28 .X29 .X16) (c (p 128 .X22 .X23 .X16) (c mz25 (c (e3 .X8 .X14 .X9) (c (e3 .X8 .X8 .X29) (c (e3 .X7 .X15 .X29) (c (md .X6 .X8 .X7 .X25) (c (um .X5 .X8 .X7) (c (e3 .X24 .X10 .X6) (c (e3 .X23 .X11 .X5) (c (e3 .X8 .X17 .X9) (c (e3 .X8 .X8 .X12) (c (md .X6 .X8 .X18 .X25) (c (um .X5 .X8 .X18) (c (e3 .X8 .X19 .X9) (c (e3 .X8 .X8 .X13) (c (md .X4 .X8 .X20 .X25) (c (um .X3 .X8 .X20) (c (e3 .X8 .X6 .X3) (c (e3 .X24 .X24 .X8) (c (e3 .X8 .X4 .X5) (c (e3 .X23 .X23 .X8) (c (e3 .X8 .X24 .X21) (c (e3 .X7 .X23 .X26) (c (md .X6 .X8 .X7 .X25) (c (um .X5 .X8 .X7) (c (s3 .X24 .X24 .X6) (c (s3 .X23 .X23 .X5) (c (e3 .X8 .X24 .X27) (c (e3 .X7 .X23 .X28) (c (md .X6 .X8 .X7 .X25) (c (um .X5 .X8 .X7) (c (s3 .X24 .X24 .X6) (c (s3 .X23 .X23 .X5) (c (e3 .X24 .X24 .X23) (c (q 128 .X22 .X24 .X16) (c rt ([]))))))))))))))))))))))))))))))))))))))))))))))
    [layout : Layout] (ex : Executable) (hex : ex = layout prog)
    (hsize : Nat.lt (ex.sizeBefore 44) (Nat.pow 2 64))
    (d : MachineData)
    (h ra seed l0 l1 l2 l3 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k32 pad out0 t0 u0 a0 b0 i1 j1 t1 a1 b1 t2 a2 b2 i2 j2 t3 u3 a3 b3 i3 j3 t4 u4 a4 b4 i4 j4 dg : BitVec 64)
    (hh : g .X16 d.regs = h)
    (hra : g .X30 d.regs = ra)
    (hinit : laneAt d h 0 seed ∧ laneAt d h 1 l0 ∧ laneAt d h 2 l1 ∧ laneAt d h 3 l2 ∧ laneAt d h 4 l3 ∧ laneAt d h 5 c2 ∧ laneAt d h 6 c3 ∧ laneAt d h 7 c4 ∧ laneAt d h 8 c5 ∧ laneAt d h 9 c6 ∧ laneAt d h 10 c7 ∧ laneAt d h 11 c8 ∧ laneAt d h 12 c9 ∧ laneAt d h 13 c10 ∧ laneAt d h 14 c11 ∧ laneAt d h 15 k32 ∧ laneAt d h 16 pad ∧ laneAt d h 17 out0 ∧ eq c2 (BitVec.ofNat 64 0x7AB1006B26F9EB64) ∧ eq c3 (BitVec.ofNat 64 0x21233394220B8457) ∧ eq c4 (BitVec.ofNat 64 0x047CB9557C9F3B43) ∧ eq c5 (BitVec.ofNat 64 0xD24F2590C0BCEE28) ∧ eq c6 (BitVec.ofNat 64 0x33EA8F71BB6016D8) ∧ eq c7 (BitVec.ofNat 64 0xB5D2697595D0A01F) ∧ eq c8 (BitVec.ofNat 64 0x9BB30A32F00E2B4F) ∧ eq c9 (BitVec.ofNat 64 0x4ACEA09317A429D1) ∧ eq c10 (BitVec.ofNat 64 0xC2B2435DFDD545C6) ∧ eq c11 (BitVec.ofNat 64 0xFDA811A785572A42) ∧ eq k32 (BitVec.ofNat 64 32))
    (hspec : eq t0 (xb (xb c2 seed) k32) ∧ eq u0 (xb c3 k32) ∧ eq a0 (mu t0 u0) ∧ eq b0 (hi t0 u0) ∧ eq i1 (xb l0 a0) ∧ eq j1 (xb l1 b0) ∧ eq t1 (xb (xb c4 seed) l2) ∧ eq a1 (mu t1 c5) ∧ eq b1 (hi t1 c5) ∧ eq t2 (xb (xb c6 seed) l3) ∧ eq a2 (mu t2 c7) ∧ eq b2 (hi t2 c7) ∧ eq i2 (xb i1 (xb a1 b2)) ∧ eq j2 (xb j1 (xb a2 b1)) ∧ eq t3 (xb i2 c8) ∧ eq u3 (xb j2 c9) ∧ eq a3 (mu t3 u3) ∧ eq b3 (hi t3 u3) ∧ eq i3 (sb i2 a3) ∧ eq j3 (sb j2 b3) ∧ eq t4 (xb i3 c10) ∧ eq u4 (xb j3 c11) ∧ eq a4 (mu t4 u4) ∧ eq b4 (hi t4 u4) ∧ eq i4 (sb i3 a4) ∧ eq j4 (sb j3 b4) ∧ eq dg (xb i4 j4)) :
    Eventually (straightlineStep ex)
      (fun s => s.pc = Int64.ofInt ra.signed ∧
        laneAt s.data h 0 seed ∧ laneAt s.data h 1 l0 ∧ laneAt s.data h 2 l1 ∧ laneAt s.data h 3 l2 ∧ laneAt s.data h 4 l3 ∧ laneAt s.data h 5 c2 ∧ laneAt s.data h 6 c3 ∧ laneAt s.data h 7 c4 ∧ laneAt s.data h 8 c5 ∧ laneAt s.data h 9 c6 ∧ laneAt s.data h 10 c7 ∧ laneAt s.data h 11 c8 ∧ laneAt s.data h 12 c9 ∧ laneAt s.data h 13 c10 ∧ laneAt s.data h 14 c11 ∧ laneAt s.data h 15 k32 ∧ laneAt s.data h 16 pad ∧ laneAt s.data h 17 dg ∧
        (∀ a, Nat.le 144 (BitVec.sub a h).toNat →
          Mem.loadBytes s.data.dmem a 1 = Mem.loadBytes d.dmem a 1) ∧
        g .X16 s.data.regs = h)
      ⟨d, layout.start⟩ := by
  have hprogList : prog = progList := by
    rw [hprog]
    simp only [hc, hp, hq, he3, ha3, hd3, hs3, hxl, hxr, hum, hmd, hmz25,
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
  have hi20 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi21 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi22 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi23 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi24 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi25 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi26 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi27 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi28 := hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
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
  have sp26 := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hlaneAt] at hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7 hi8 hi9 hi10 hi11 hi12 hi13 hi14 hi15 hi16 hi17
  simp only [heq] at hi18 hi19 hi20 hi21 hi22 hi23 hi24 hi25 hi26 hi27 hi28
  simp only [heq, hxb, had, hmu, hhi, han, hsb, hsl, hsr] at sp0 sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12 sp13 sp14 sp15 sp16 sp17 sp18 sp19 sp20 sp21 sp22 sp23 sp24 sp25 sp26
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
  refine main_run (ds := (layout progList).program.drop 44)
    (pc := layout.start) (r := fun a => gv a d)
    (m := d.dmem) (st := d.status) (sp := d.regs.SP)
    layout.instrSize hh'
    hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7 hi8 hi9 hi10 hi11 hi12 hi13 hi14 hi15 hi16 hi17
    sp0 sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12 sp13 sp14 sp15 sp16 sp17 sp18 sp19 sp20 sp21 sp22 sp23 sp24 sp25 sp26
    ⟨fun a => rfl, rfl, rfl, rfl⟩ ?_
  intro d' r' hInv hr16
  show Eventually (straightlineStep ex) _
    ⟨d', Int64.ofInt (gv .X30 d).signed⟩
  rw [hra']
  refine Eventually.done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi12
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi13
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi14
  · rw [hlaneAt, hInv.dmem]; exact fin_lane_init (by omega) hi15
  · rw [hlaneAt, hInv.dmem]; exact fin_lane12
  · rw [hlaneAt, hInv.dmem]; exact fin_lane13
  · intro a ha; rw [hInv.dmem]; exact fin_frame ha
  · rw [hg, hrg]
    have hr := hInv.regs .X16
    rw [hr16] at hr
    exact hr

#print axioms result

end Contribution
