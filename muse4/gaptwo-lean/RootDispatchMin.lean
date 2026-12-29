-- RootDispatchMin: proof body for plumbing/Root.lean root_of_inputs (h0 hS hL h11 in scope, AssemblyMin opened). Uncompiled.
:= by
  intro one two four hone htwo hfour; subst hone; subst htwo; subst hfour
  intro F _ _ _ k r hk hq h2 h hh
  simp only [Nat.cast_ofNat] at h2
  intro q a b agree L L2 Nm S Q e d κ Pr p1 p2 C1 C2 H2 B lhs tr
  have h0' : L2 + (k + 2) * L = S := h0 hk h2 h hh
  have hSig : (L2 : ℂ) + ((k + 2 : ℕ) : ℂ) * (L : ℂ) = (S : ℂ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, h0']
  have hq1 : 1 ≤ q := by rw [show q = 2 ^ r from hq]; positivity
  have hc1 : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by rw [Nat.cast_sub hq1, Nat.cast_one]
  have hc2 : ((q ^ 2 - q : ℕ) : ℂ) = (q : ℂ) ^ 2 - (q : ℂ) := by
    rw [Nat.cast_sub (Nat.le_self_pow (by norm_num) q), Nat.cast_pow]
  rw [show lhs = ((2 : ℕ) : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ) from rfl,
    show B = (q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ) from rfl]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  refine ⟨h0', ?_, ?_⟩
  · intro hr
    obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10⟩ := hS hk hr hq h2 h hh
    obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10⟩ := hL hk hr hq h2 h hh
    exact ⟨fun x y => assembly_k0_a0 hSig hc1 (hS1 x y) (hL1 x y),
      fun x y z => assembly_k0_tr0 hSig (hS2 x y z) (hL2 x y z),
      fun x y z => assembly_k0_tr1 hSig (hS3 x y z) (hL3 x y z),
      fun x y => assembly_k1_beq hSig hc1 (hS4 x y) (hL4 x y),
      fun x y => assembly_k1_bne hSig (hS5 x y) (hL5 x y),
      fun x y => assembly_k2_ane hSig (hS6 x y) (hL6 x y),
      fun x y z => assembly_k2_a0b0 hSig hc1 hc2 (hS7 x y z) (hL7 x y z),
      fun x y z => assembly_k2_a0bne hSig hc1 (hS8 x y z) (hL8 x y z),
      fun x y => assembly_k3_b0 hSig hc1 (hS9 x y) (hL9 x y),
      fun x y => assembly_k3_bne hSig (hS10 x y) (hL10 x y)⟩
  · intro hr1; exact h11 hk hr1 hq h2 h hh
