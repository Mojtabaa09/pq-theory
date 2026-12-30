import EthLib.Execution.Proofs.Evm.Precompiles.AltBn128.Group
import EthLib.Cryptography.Proofs.AltBn128.Order

/-!
Exact scalar fiber, collision criterion and image size of the executed
alt_bn128 ECMUL precompile on canonical 96-byte inputs, for every fork,
at sufficient gas, and every on-curve point.  The scalar is the full
32-byte integer, not reduced, and `2 ^ 256 = 5 * q + r` with
`r = 2 ^ 256 - 5 * q`, so the fibers are non-uniform: 6 or 5.
-/

open EthLib.Cryptography.AltBn128
open EthLib.Execution.Evm.Precompiles.AltBn128
open EthLib.Execution.Evm (bufferRead)

namespace EcmulExact

private lemma five_mul_lt : 5 * Fr.modulus < 2 ^ 256 := by decide

private lemma lt_six_mul : 2 ^ 256 < 6 * Fr.modulus := by decide

private lemma modulus_pos : 0 < Fr.modulus := by decide

private lemma modulus_lt : Fr.modulus < 2 ^ 256 :=
  Nat.lt_trans (by have h := modulus_pos; omega) five_mul_lt

private lemma remainder_lt : 2 ^ 256 - 5 * Fr.modulus < Fr.modulus := by
  have h1 := five_mul_lt
  have h2 := lt_six_mul
  omega

/-- On a canonical input the executed ECMUL returns the encoding of the
scalar multiple, for every fork once the gas covers the price. -/
private lemma eval {fork : EthLib.Base.Fork} {gas : Nat} {p : Point}
    (hp : p.isOnCurve = true) (hgas : ecmulGas fork ≤ gas)
    {a : Nat} (ha : a < 2 ^ 256) :
    ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩ gas =
      .ok ⟨(g1ToBytes (Point.mulNat a p)).toArray⟩ := by
  have hlen : (g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).length = 96 := by
    simp [length_g1ToBytes]
  have hpoint : bufferRead
        ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩ 0 64 =
      g1ToBytes p := by
    rw [EthLib.Execution.Evm.bufferRead_of_le (by omega)]
    simp [List.take_left' (length_g1ToBytes p)]
  have hscalar : bufferRead
        ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩ 64 32 =
      (EthLib.Base.ByteOrder.toBE 32 a).toList := by
    rw [EthLib.Execution.Evm.bufferRead_of_le (by omega)]
    rw [List.drop_left' (length_g1ToBytes p)]
    exact List.take_of_length_le
      (le_of_eq (EthLib.Base.ByteOrder.length_toList_toBE 32 a))
  have hlt : a < 256 ^ 32 := by
    have h : (256 : Nat) ^ 32 = 2 ^ 256 := by decide
    omega
  refine (ecmul_eq_ok_iff fork _ gas _).mpr ⟨hgas, p, ?_, ?_⟩
  · rw [hpoint]
    exact bytesToG1_g1ToBytes hp
  · rw [hscalar, EthLib.Base.ByteOrder.ofBE_toBE_of_lt hlt]

private lemma mulNat_infinity (a : Nat) :
    Point.mulNat a Point.infinity = Point.infinity := by
  refine (Point.toPoint_inj (Point.isOnCurve_mulNat a rfl) rfl).mp ?_
  rw [Point.toPoint_mulNat a rfl, Point.toPoint_infinity]
  exact nsmul_zero a

private lemma nsmul_mod (P : curve.Point) (a : Nat) :
    a • P = (a % Fr.modulus) • P := by
  conv_lhs => rw [← Nat.div_add_mod a Fr.modulus]
  simp [add_nsmul, mul_nsmul, nsmul_order]

private lemma nsmul_inj {p : Point} (hp : p.isOnCurve = true)
    (hp0 : p ≠ Point.infinity) {s t : Nat}
    (hs : s < Fr.modulus) (ht : t < Fr.modulus)
    (h : s • p.toPoint = t • p.toPoint) : s = t := by
  have hne : p.toPoint ≠ 0 := fun h0 => hp0 ((Point.toPoint_eq_zero hp).mp h0)
  have hord : addOrderOf p.toPoint = Fr.modulus :=
    addOrderOf_eq_prime (nsmul_order _) hne
  have key : ∀ k : ZMod Fr.modulus, k • p.toPoint = 0 ↔ (k = 0) := by
    intro k
    rw [smul_eq_val_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord]
    constructor
    · intro hdvd
      have hval : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt k)
      exact (ZMod.val_eq_zero k).mp hval
    · intro hk
      rw [hk]
      exact Nat.dvd_zero _
  have hsub : ((s : ZMod Fr.modulus) - (t : ZMod Fr.modulus)) • p.toPoint = 0 := by
    rw [sub_smul, smul_eq_val_nsmul, smul_eq_val_nsmul,
      ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt ht, h, sub_self]
  have hcast : (s : ZMod Fr.modulus) = (t : ZMod Fr.modulus) :=
    sub_eq_zero.mp ((key _).mp hsub)
  have := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt ht] at this

private lemma mulNat_eq_iff {p : Point} (hp : p.isOnCurve = true)
    (hp0 : p ≠ Point.infinity) (a b : Nat) :
    Point.mulNat a p = Point.mulNat b p ↔ (a % Fr.modulus = b % Fr.modulus) := by
  constructor
  · intro h
    have htop : a • p.toPoint = b • p.toPoint := by
      rw [← Point.toPoint_mulNat a hp, ← Point.toPoint_mulNat b hp, h]
    rw [nsmul_mod _ a, nsmul_mod _ b] at htop
    exact nsmul_inj hp hp0 (Nat.mod_lt _ modulus_pos) (Nat.mod_lt _ modulus_pos) htop
  · intro h
    refine (Point.toPoint_inj (Point.isOnCurve_mulNat a hp)
      (Point.isOnCurve_mulNat b hp)).mp ?_
    rw [Point.toPoint_mulNat a hp, Point.toPoint_mulNat b hp, nsmul_mod _ a, nsmul_mod _ b, h]

private lemma g1ToBytes_inj {x y : Point}
    (hx : x.isOnCurve = true) (hy : y.isOnCurve = true)
    (h : g1ToBytes x = g1ToBytes y) : x = y := by
  have h1 := bytesToG1_g1ToBytes hx
  have h2 := bytesToG1_g1ToBytes hy
  rw [h] at h1
  exact Except.ok.inj (h1.symm.trans h2)

/-- Two canonical scalars collide exactly when the point is infinity or
the scalars agree modulo the group order. -/
private lemma collision {fork : EthLib.Base.Fork} {gas : Nat} {p : Point}
    (hp : p.isOnCurve = true) (hgas : ecmulGas fork ≤ gas)
    {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩ gas =
      ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 b).toList).toArray⟩ gas ↔
      (p = Point.infinity ∨ a % Fr.modulus = b % Fr.modulus) := by
  rw [eval hp hgas ha, eval hp hgas hb]
  constructor
  · intro h
    by_cases hp0 : p = Point.infinity
    · exact Or.inl hp0
    · refine Or.inr ?_
      have hlist : g1ToBytes (Point.mulNat a p) = g1ToBytes (Point.mulNat b p) := by
        have h2 := congrArg (fun z : ByteArray => z.data.toList) (Except.ok.inj h)
        simpa using h2
      exact (mulNat_eq_iff hp hp0 a b).mp
        (g1ToBytes_inj (Point.isOnCurve_mulNat a hp) (Point.isOnCurve_mulNat b hp) hlist)
  · intro h
    rcases h with rfl | hmod
    · rw [mulNat_infinity, mulNat_infinity]
    · by_cases hp0 : p = Point.infinity
      · subst hp0
        rw [mulNat_infinity, mulNat_infinity]
      · rw [(mulNat_eq_iff hp hp0 a b).mpr hmod]

/-- A residue class modulo the group order meets `[0, 2 ^ 256)` in
exactly 6 points below the remainder threshold and exactly 5 above it. -/
private lemma card_residue {s : Nat} (hs : s < Fr.modulus) :
    (Finset.filter (fun a : Nat => a % Fr.modulus = s) (Finset.range (2 ^ 256))).card =
      if s < 2 ^ 256 - 5 * Fr.modulus then 6 else 5 := by
  have hset : Finset.filter (fun a : Nat => a % Fr.modulus = s) (Finset.range (2 ^ 256)) =
      Finset.image (fun k : Nat => k * Fr.modulus + s)
        (Finset.range (if s < 2 ^ 256 - 5 * Fr.modulus then 6 else 5)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ha, hamod⟩
      refine ⟨a / Fr.modulus, ?_, ?_⟩
      · by_cases hsr : s < 2 ^ 256 - 5 * Fr.modulus
        · rw [ite_eq_left hsr]
          by_contra hk
          push Not at hk
          have hmul : 6 * Fr.modulus ≤ (a / Fr.modulus) * Fr.modulus :=
            Nat.mul_le_mul_right _ hk
          have hdecomp : a = (a / Fr.modulus) * Fr.modulus + s := by
            have h := Nat.div_add_mod a Fr.modulus
            rw [hamod, Nat.mul_comm] at h
            omega
          have h2 := lt_six_mul
          omega
        · rw [ite_eq_right hsr]
          by_contra hk
          push Not at hk
          have hmul : 5 * Fr.modulus ≤ (a / Fr.modulus) * Fr.modulus :=
            Nat.mul_le_mul_right _ hk
          have hdecomp : a = (a / Fr.modulus) * Fr.modulus + s := by
            have h := Nat.div_add_mod a Fr.modulus
            rw [hamod, Nat.mul_comm] at h
            omega
          have h1 := five_mul_lt
          omega
      · have h := Nat.div_add_mod a Fr.modulus
        rw [hamod, Nat.mul_comm] at h
        omega
    · rintro ⟨k, hk, rfl⟩
      constructor
      · by_cases hsr : s < 2 ^ 256 - 5 * Fr.modulus
        · rw [ite_eq_left hsr] at hk
          have hmul : k * Fr.modulus ≤ 5 * Fr.modulus :=
            Nat.mul_le_mul_right _ (by omega)
          have h1 := five_mul_lt
          omega
        · rw [ite_eq_right hsr] at hk
          have hmul : k * Fr.modulus ≤ 4 * Fr.modulus :=
            Nat.mul_le_mul_right _ (by omega)
          have h1 := five_mul_lt
          omega
      · rw [Nat.add_comm (k * Fr.modulus) s, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hs]
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro k _ l _ h
  have hkdiv : (k * Fr.modulus + s) / Fr.modulus = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ modulus_pos, Nat.div_eq_of_lt hs,
      zero_add]
  have hldiv : (l * Fr.modulus + s) / Fr.modulus = l := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ modulus_pos, Nat.div_eq_of_lt hs,
      zero_add]
  have := congrArg (fun n : Nat => n / Fr.modulus) h
  rw [hkdiv, hldiv] at this
  exact this

theorem result {fork : EthLib.Base.Fork} {gas : Nat} {p : Point}
    (hp : p.isOnCurve = true) (hgas : ecmulGas fork ≤ gas) :
    (∀ a : Nat, a < 2 ^ 256 →
      ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩ gas =
        .ok ⟨(g1ToBytes (Point.mulNat a p)).toArray⟩) ∧
    (∀ a b : Nat, a < 2 ^ 256 → b < 2 ^ 256 →
      (ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩ gas =
        ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 b).toList).toArray⟩ gas ↔
        (p = Point.infinity ∨ a % Fr.modulus = b % Fr.modulus))) ∧
    (∀ out : ByteArray,
      (∃ a : Nat, a < 2 ^ 256 ∧
        ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩ gas =
          .ok out) →
      (Finset.filter
        (fun a : Nat =>
          ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩ gas =
            .ok out)
        (Finset.range (2 ^ 256))).card =
        if p = Point.infinity then 2 ^ 256
        else if ∃ a : Nat, a < 2 ^ 256 - 5 * Fr.modulus ∧
            ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩ gas =
              .ok out then 6 else 5) ∧
    (Finset.image
      (fun a : Nat =>
        ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩ gas)
      (Finset.range (2 ^ 256))).card =
      if p = Point.infinity then 1 else Fr.modulus := by
  refine ⟨fun a ha => eval hp hgas ha, fun a b ha hb => collision hp hgas ha hb, ?_, ?_⟩
  · intro out hmem
    obtain ⟨a0, ha0, hout⟩ := hmem
    by_cases hp0 : p = Point.infinity
    · rw [ite_eq_left hp0]
      have hfilter : Finset.filter
          (fun a : Nat =>
            ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩
              gas = .ok out)
          (Finset.range (2 ^ 256)) = Finset.range (2 ^ 256) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro ha
        have hcol := (collision hp hgas ha ha0).mpr (Or.inl hp0)
        rw [hcol, hout]
      rw [hfilter, Finset.card_range]
    · rw [ite_eq_right hp0]
      have hfilter : Finset.filter
          (fun a : Nat =>
            ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩
              gas = .ok out)
          (Finset.range (2 ^ 256)) =
          Finset.filter (fun a : Nat => a % Fr.modulus = a0 % Fr.modulus)
            (Finset.range (2 ^ 256)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨ha, hEa⟩
          refine ⟨ha, ?_⟩
          have hcol := (collision hp hgas ha ha0).mp (by rw [hEa, hout])
          rcases hcol with h | h
          · exact absurd h hp0
          · exact h
        · rintro ⟨ha, hmod⟩
          refine ⟨ha, ?_⟩
          have hcol := (collision hp hgas ha ha0).mpr (Or.inr hmod)
          rw [hcol, hout]
      rw [hfilter, card_residue (Nat.mod_lt _ modulus_pos)]
      by_cases hcond : ∃ a : Nat, a < 2 ^ 256 - 5 * Fr.modulus ∧
          ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩
            gas = .ok out
      · rw [ite_eq_left hcond]
        obtain ⟨a, har, hEa⟩ := hcond
        have ha : a < 2 ^ 256 := Nat.lt_trans har (by
          have h1 := five_mul_lt
          have hpos := modulus_pos
          omega)
        have hcol := (collision hp hgas ha ha0).mp (by rw [hEa, hout])
        have hmod : a % Fr.modulus = a0 % Fr.modulus := by
          rcases hcol with h | h
          · exact absurd h hp0
          · exact h
        have ha_lt : a < Fr.modulus := Nat.lt_trans har remainder_lt
        rw [Nat.mod_eq_of_lt ha_lt] at hmod
        rw [ite_eq_left (hmod ▸ har)]
      · rw [ite_eq_right hcond, ite_eq_right]
        intro hs
        apply hcond
        refine ⟨a0 % Fr.modulus, hs, ?_⟩
        have hs_lt : a0 % Fr.modulus < 2 ^ 256 :=
          Nat.lt_trans (Nat.mod_lt _ modulus_pos) modulus_lt
        have hcol := (collision hp hgas hs_lt ha0).mpr
          (Or.inr (by rw [Nat.mod_mod]))
        rw [hcol, hout]
  · by_cases hp0 : p = Point.infinity
    · rw [ite_eq_left hp0]
      have himage : Finset.image
          (fun a : Nat =>
            ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩
              gas)
          (Finset.range (2 ^ 256)) =
          {ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 0).toList).toArray⟩
            gas} := by
        ext z
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact (collision hp hgas ha (by decide)).mpr (Or.inl hp0)
        · intro hz
          exact ⟨0, by decide, hz.symm⟩
      rw [himage, Finset.card_singleton]
    · rw [ite_eq_right hp0]
      have himage : Finset.image
          (fun a : Nat =>
            ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩
              gas)
          (Finset.range (2 ^ 256)) =
          Finset.image
            (fun a : Nat =>
              ecmul fork ⟨(g1ToBytes p ++ (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩
                gas)
            (Finset.range Fr.modulus) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨a % Fr.modulus, Nat.mod_lt _ modulus_pos, ?_⟩
          have hs_lt : a % Fr.modulus < 2 ^ 256 :=
            Nat.lt_trans (Nat.mod_lt _ modulus_pos) modulus_lt
          exact (collision hp hgas hs_lt ha).mpr (Or.inr (by rw [Nat.mod_mod]))
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s, Nat.lt_trans hs modulus_lt, rfl⟩
      rw [himage, Finset.card_image_of_injOn, Finset.card_range]
      intro s hs t ht h
      simp only [Finset.coe_range, Set.mem_Iio] at hs ht
      have hcol := (collision hp hgas (Nat.lt_trans hs modulus_lt)
        (Nat.lt_trans ht modulus_lt)).mp h
      have hmod : s % Fr.modulus = t % Fr.modulus := by
        rcases hcol with h' | h'
        · exact absurd h' hp0
        · exact h'
      rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at hmod

end EcmulExact
