import EthLib.Cryptography.Proofs.Secp256k1.Ecdh
import EthLib.Base.Proofs.ByteOrder

open EthLib.Cryptography.Secp256k1

namespace EcdhExact

private lemma exists_ok {pk : Point} (hinf : pk ≠ Point.infinity)
    (hc : pk.isOnCurve = true) {a : Fn} (ha : a ≠ 0) :
    ∃ z, ecdh a pk = .ok z := by
  unfold ecdh
  simp only [hinf, hc, Bool.not_true, Bool.false_eq_true, ite_false]
  cases hm : Point.mul a pk with
  | infinity => exact absurd hm (mul_ne_infinity ha hc hinf)
  | affine x y => exact ⟨_, rfl⟩

private lemma witness {pk : Point} (hinf : pk ≠ Point.infinity)
    (hc : pk.isOnCurve = true) {a : Fn} (ha : a ≠ 0) :
    ∃ x y : Fp, (Point.affine x y).isOnCurve = true ∧
      Point.toPoint (Point.affine x y) = Fn.toZMod a • Point.toPoint pk ∧
      ∃ z, ecdh a pk = .ok z ∧
        z.toList = (EthLib.Base.ByteOrder.toBE 32 x.val).toList := by
  obtain ⟨z, hz⟩ := exists_ok hinf hc ha
  obtain ⟨-, -, -, x, y, hxy, hpt, hzl⟩ := ecdh_eq_ok_iff.mp hz
  exact ⟨x, y, hxy, hpt, z, hz, hzl⟩

private lemma smul_eq_zero_iff {pk : Point} (hinf : pk ≠ Point.infinity)
    (hc : pk.isOnCurve = true) (k : ZMod Fn.modulus) :
    k • Point.toPoint pk = 0 ↔ k = 0 := by
  have hne : Point.toPoint pk ≠ 0 := fun h0 =>
    hinf ((Point.toPoint_eq_zero hc).mp h0)
  have hord : addOrderOf (Point.toPoint pk) = Fn.modulus :=
    addOrderOf_eq_prime (nsmul_order _) hne
  rw [smul_eq_val_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord]
  constructor
  · intro hdvd
    have hval : k.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt k)
    exact (ZMod.val_eq_zero k).mp hval
  · intro hk
    rw [hk]
    exact dvd_zero _

private lemma eq_of_smul_eq {pk : Point} (hinf : pk ≠ Point.infinity)
    (hc : pk.isOnCurve = true) {a b : Fn}
    (h : Fn.toZMod a • Point.toPoint pk = Fn.toZMod b • Point.toPoint pk) :
    a = b := by
  have hsub : (Fn.toZMod a - Fn.toZMod b) • Point.toPoint pk = 0 := by
    rw [sub_smul, h, sub_self]
  have := (smul_eq_zero_iff hinf hc _).mp hsub
  have hab : Fn.toZMod a = Fn.toZMod b := sub_eq_zero.mp this
  exact Fn.toZMod.injective hab

private lemma eq_neg_of_smul_eq_neg {pk : Point} (hinf : pk ≠ Point.infinity)
    (hc : pk.isOnCurve = true) {a b : Fn}
    (h : Fn.toZMod a • Point.toPoint pk = -(Fn.toZMod b • Point.toPoint pk)) :
    a = -b := by
  have hsub : (Fn.toZMod a + Fn.toZMod b) • Point.toPoint pk = 0 := by
    rw [add_smul, h, neg_add_cancel]
  have := (smul_eq_zero_iff hinf hc _).mp hsub
  have hab : Fn.toZMod a = -Fn.toZMod b := eq_neg_of_add_eq_zero_left this
  apply Fn.toZMod.injective
  rw [Fn.toZMod_neg]
  exact hab

private lemma ne_neg_self {a : Fn} (ha : a ≠ 0) : a ≠ -a := by
  intro h
  have hz : Fn.toZMod a = -Fn.toZMod a := by
    have := congrArg Fn.toZMod h
    rwa [Fn.toZMod_neg] at this
  have h2 : (2 : ZMod Fn.modulus) * Fn.toZMod a = 0 := by
    have h := congrArg (· + Fn.toZMod a) hz
    simpa [two_mul] using h
  have h2ne : (2 : ZMod Fn.modulus) ≠ 0 := by decide
  have : Fn.toZMod a = 0 := by
    rcases mul_eq_zero.mp h2 with h' | h'
    · exact absurd h' h2ne
    · exact h'
  apply ha
  apply Fn.toZMod.injective
  rw [this, map_zero]

private lemma collision {pk : Point} (hinf : pk ≠ Point.infinity)
    (hc : pk.isOnCurve = true) {a b : Fn} (ha : a ≠ 0) (hb : b ≠ 0) :
    (ecdh a pk = ecdh b pk ↔ (a = b ∨ a = -b)) := by
  constructor
  · intro h
    obtain ⟨xa, ya, hca, hpa, za, hza, hzla⟩ := witness hinf hc ha
    obtain ⟨xb, yb, hcb, hpb, zb, hzb, hzlb⟩ := witness hinf hc hb
    have hzz : za = zb := by
      have : (Except.ok za : Except Secp256k1Error (Vector UInt8 32)) = Except.ok zb := by rw [← hza, ← hzb]; exact h
      exact Except.ok.inj this
    have hbytes : EthLib.Base.ByteOrder.toBE 32 xa.val =
        EthLib.Base.ByteOrder.toBE 32 xb.val := by
      apply Vector.toList_inj.mp
      rw [← hzla, ← hzlb, hzz]
    have hbound : ∀ x : Fp, x.val < 256 ^ 32 := by
      intro x
      have h1 : x.val < Fp.modulus := x.isLt
      have h2 : Fp.modulus < 256 ^ 32 := by decide
      exact lt_trans h1 h2
    have hx : xa = xb :=
      Fin.ext (EthLib.Base.ByteOrder.toBE_inj (hbound xa) (hbound xb) hbytes)
    subst hx
    rcases Ecdsa.laws.y_eq_or_eq_neg hca hcb with hy | hy
    · left
      apply eq_of_smul_eq hinf hc
      rw [← hpa, ← hpb, hy]
    · right
      apply eq_neg_of_smul_eq_neg hinf hc
      rw [← hpa, ← hpb, hy]
      have hneg : Point.affine xa (-ya) = -(Point.affine xa ya) := rfl
      rw [hneg, Point.toPoint_neg hca, neg_neg]
  · rintro (rfl | rfl)
    · rfl
    · obtain ⟨x, y, hxy, hpt, z, hz, hzl⟩ := witness hinf hc hb
      have hnegcurve : (Point.affine x (-y)).isOnCurve = true := by
        have hneg : Point.affine x (-y) = -(Point.affine x y) := rfl
        rw [hneg]
        exact Point.isOnCurve_neg hxy
      have hnegpt : Point.toPoint (Point.affine x (-y)) =
          Fn.toZMod (-b) • Point.toPoint pk := by
        have hneg : Point.affine x (-y) = -(Point.affine x y) := rfl
        rw [hneg, Point.toPoint_neg hxy, hpt, Fn.toZMod_neg, neg_smul]
      have hok : ecdh (-b) pk = .ok z :=
        ecdh_eq_ok_iff.mpr ⟨hinf, hc, neg_ne_zero.mpr hb, x, -y, hnegcurve,
          hnegpt, hzl⟩
      rw [hok, hz]

private lemma fiber_card {pk : Point} (hinf : pk ≠ Point.infinity)
    (hc : pk.isOnCurve = true) {a : Fn} (ha : a ≠ 0) :
    Nat.card {b : Fn // ecdh b pk = ecdh a pk} = 2 := by
  have hset : {b : Fn | ecdh b pk = ecdh a pk} = {a, -a} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have hb : b ≠ 0 := by
        rintro rfl
        obtain ⟨z, hz⟩ := exists_ok hinf hc ha
        rw [hz] at h
        have h0 : ecdh 0 pk ≠ .ok z := by
          intro h0
          exact (ecdh_eq_ok_iff.mp h0).2.2.1 rfl
        exact h0 h
      rcases (collision hinf hc hb ha).mp h with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
    · rintro (rfl | rfl)
      · rfl
      · exact (collision hinf hc (neg_ne_zero.mpr ha) ha).mpr (Or.inr rfl)
  have hcard : Nat.card {b : Fn // ecdh b pk = ecdh a pk} =
      Set.ncard {b : Fn | ecdh b pk = ecdh a pk} := rfl
  rw [hcard, hset, Set.ncard_pair (ne_neg_self ha)]

theorem result :
    ∀ pk : EthLib.Cryptography.Secp256k1.Point,
      pk ≠ EthLib.Cryptography.Secp256k1.Point.infinity →
      pk.isOnCurve = true →
      (∀ a b : EthLib.Cryptography.Secp256k1.Fn, a ≠ 0 → b ≠ 0 →
        (EthLib.Cryptography.Secp256k1.ecdh a pk =
            EthLib.Cryptography.Secp256k1.ecdh b pk ↔ (a = b ∨ a = -b))) ∧
      (∀ a : EthLib.Cryptography.Secp256k1.Fn, a ≠ 0 →
        Nat.card {b : EthLib.Cryptography.Secp256k1.Fn //
          EthLib.Cryptography.Secp256k1.ecdh b pk =
            EthLib.Cryptography.Secp256k1.ecdh a pk} = 2) ∧
      Nat.card {z : Vector UInt8 32 // ∃ a : EthLib.Cryptography.Secp256k1.Fn,
          a ≠ 0 ∧ EthLib.Cryptography.Secp256k1.ecdh a pk = .ok z} =
        (EthLib.Cryptography.Secp256k1.Fn.modulus - 1) / 2 := by
  intro pk hinf hc
  refine ⟨fun a b ha hb => collision hinf hc ha hb,
    fun a ha => fiber_card hinf hc ha, ?_⟩
  -- Image counting: nonzero keys partition into fibers of size two.
  classical
  -- The secret map, from nonzero keys to attained secrets.
  set f : {a : Fn // a ≠ 0} →
      {z : Vector UInt8 32 // ∃ a : Fn, a ≠ 0 ∧ ecdh a pk = .ok z} :=
    fun a => ⟨Classical.choose (exists_ok hinf hc a.2), a.1, a.2,
      Classical.choose_spec (exists_ok hinf hc a.2)⟩ with hf
  have hf_spec : ∀ a : {a : Fn // a ≠ 0}, ecdh a.1 pk = .ok (f a).1 :=
    fun a => Classical.choose_spec (exists_ok hinf hc a.2)
  have hfiber : ∀ t : {z : Vector UInt8 32 // ∃ a : Fn, a ≠ 0 ∧ ecdh a pk = .ok z},
      Nat.card {a : {a : Fn // a ≠ 0} // f a = t} = 2 := by
    intro t
    obtain ⟨a₀, ha₀, ht₀⟩ := t.2
    have hne : ∀ b : Fn, ecdh b pk = ecdh a₀ pk → b ≠ 0 := by
      intro b hb hb0
      subst hb0
      rw [ht₀] at hb
      exact (ecdh_eq_ok_iff.mp hb).2.2.1 rfl
    have hequiv : Nat.card {a : {a : Fn // a ≠ 0} // f a = t} =
        Nat.card {b : Fn // ecdh b pk = ecdh a₀ pk} := by
      apply Nat.card_congr
      refine ⟨fun a => ⟨a.1.1, ?_⟩, fun b => ⟨⟨b.1, hne b.1 b.2⟩, ?_⟩,
        fun a => Subtype.ext (Subtype.ext rfl), fun b => Subtype.ext rfl⟩
      · rw [hf_spec a.1, ht₀]
        congr 1
        exact congrArg Subtype.val a.2
      · apply Subtype.ext
        have h1 : (Except.ok (f ⟨b.1, hne b.1 b.2⟩).1 :
            Except Secp256k1Error (Vector UInt8 32)) = Except.ok t.1 :=
          (hf_spec ⟨b.1, hne b.1 b.2⟩).symm.trans (b.2.trans ht₀)
        exact Except.ok.inj h1
    rw [hequiv]
    exact fiber_card hinf hc ha₀
  have hD : Nat.card {a : Fn // a ≠ 0} = Fn.modulus - 1 := by
    have hFn : Nat.card Fn = Fn.modulus := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    calc Nat.card {a : Fn // a ≠ 0} = Set.ncard ({0} : Set Fn)ᶜ := rfl
      _ = Nat.card Fn - 1 := by
          rw [Set.ncard_compl _ (Set.finite_singleton 0), Set.ncard_singleton]
      _ = Fn.modulus - 1 := by rw [hFn]
  have hfinT : Finite {z : Vector UInt8 32 // ∃ a : Fn, a ≠ 0 ∧ ecdh a pk = .ok z} := by
    apply Finite.of_surjective f
    intro t
    obtain ⟨a₀, ha₀, ht₀⟩ := t.2
    refine ⟨⟨a₀, ha₀⟩, Subtype.ext ?_⟩
    have h1 := hf_spec ⟨a₀, ha₀⟩
    rw [ht₀] at h1
    exact Except.ok.inj h1.symm
  have hftypeT : Fintype {z : Vector UInt8 32 // ∃ a : Fn, a ≠ 0 ∧ ecdh a pk = .ok z} :=
    @Fintype.ofFinite _ hfinT
  have hcount : Nat.card {a : Fn // a ≠ 0} =
      2 * Nat.card {z : Vector UInt8 32 // ∃ a : Fn, a ≠ 0 ∧ ecdh a pk = .ok z} := by
    calc Nat.card {a : Fn // a ≠ 0}
        = Nat.card (Σ t : {z : Vector UInt8 32 // ∃ a : Fn, a ≠ 0 ∧ ecdh a pk = .ok z},
            {a : {a : Fn // a ≠ 0} // f a = t}) :=
          Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
      _ = ∑ t ∈ @Finset.univ _ hftypeT,
            Nat.card {a : {a : Fn // a ≠ 0} // f a = t} := @Nat.card_sigma _ _ hftypeT _
      _ = ∑ _t ∈ @Finset.univ _ hftypeT, 2 :=
          Finset.sum_congr rfl (fun t _ => hfiber t)
      _ = 2 * Nat.card {z : Vector UInt8 32 // ∃ a : Fn, a ≠ 0 ∧ ecdh a pk = .ok z} := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            @Nat.card_eq_fintype_card _ hftypeT, mul_comm]
  omega

end EcdhExact
