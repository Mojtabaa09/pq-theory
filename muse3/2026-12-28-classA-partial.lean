private abbrev triA (i j k : Fin 4) : Finset (Fin 4) := {i, j, k}
private abbrev domA (x : Fin 4 → F) (i j k : Fin 4) (c : F) :=
  (F × F) ⊕ ({m : Fin 4 // m ∈ triA i j k} × {s : F // s ≠ 0} × F) ⊕
    (({t : F // t ∉ ({x i, x j, x k} : Finset F)} × {s : F // s ≠ 0}) ⊕ {a : F // a ≠ c}) × Fin 3
private def evA (u : F × F) (t : F) : F := u.1 + u.2 * t
private def mnA (i j k : Fin 4) (p : Fin 3) : Fin 4 × Fin 4 := ![(i, j), (j, k), (i, k)] p
private def nxtA (i j k m : Fin 4) : Fin 4 := if m = i then j else if m = j then k else i
private def vp (x : Fin 4 → F) (i j k : Fin 4) (r : Fin 4 → F) (p : Fin 3) : F × F :=
  (r (mnA i j k p).2 - (r (mnA i j k p).1 - r (mnA i j k p).2) /
    (x (mnA i j k p).2 - x (mnA i j k p).1) * x (mnA i j k p).1,
   (r (mnA i j k p).1 - r (mnA i j k p).2) / (x (mnA i j k p).2 - x (mnA i j k p).1))
private theorem mnS {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : Fin 3) :
    (mnA i j k p).1 ∈ triA i j k ∧ (mnA i j k p).2 ∈ triA i j k ∧ (mnA i j k p).1 ≠ (mnA i j k p).2 := by
  fin_cases p <;> simp [triA, mnA, hij, hik, hjk]
private theorem nxtS {i j k m : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hm : m ∈ triA i j k) :
    nxtA i j k m ∈ triA i j k ∧ nxtA i j k m ≠ m := by
  simp only [triA, mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl <;>
    simp [nxtA, hij, hij.symm, hik, hik.symm, hjk, hjk.symm]
private theorem vpS (hx : Function.Injective x) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (r : Fin 4 → F) (p : Fin 3) :
    evA (vp x i j k r p) (x (mnA i j k p).1) = r (mnA i j k p).2 ∧
    evA (vp x i j k r p) (x (mnA i j k p).2) = r (mnA i j k p).1 := by
  have hne : x (mnA i j k p).2 - x (mnA i j k p).1 ≠ 0 := sub_ne_zero.mpr (hx.ne (mnS hij hik hjk p).2.2.symm)
  constructor <;> simp only [evA, vp] <;> field_simp <;> ring
private theorem vpN (hx : Function.Injective x) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {r : Fin 4 → F} (hri : r i ≠ r j) (hrik : r i ≠ r k) (hrjk : r j ≠ r k)
    {p p' : Fin 3} (hpp : p ≠ p') : vp x i j k r p ≠ vp x i j k r p' := by
  have e0 := vpS hx hij hik hjk r 0; have e1 := vpS hx hij hik hjk r 1; have e2 := vpS hx hij hik hjk r 2
  simp only [mnA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at e0 e1 e2
  intro h; have hp3 : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2 := by
    intro p; fin_cases p <;> simp
  rcases hp3 p with rfl | rfl | rfl <;> rcases hp3 p' with rfl | rfl | rfl <;> first
    | exact hpp rfl
    | (have h1 := congrArg (fun v => evA v (x j)) h; rw [e0.2, e1.1] at h1; exact hrik h1)
    | (have h1 := congrArg (fun v => evA v (x j)) h; rw [e1.1, e0.2] at h1; exact hrik h1.symm)
    | (have h1 := congrArg (fun v => evA v (x i)) h; rw [e0.1, e2.1] at h1; exact hrjk h1)
    | (have h1 := congrArg (fun v => evA v (x i)) h; rw [e2.1, e0.1] at h1; exact hrjk h1.symm)
    | (have h1 := congrArg (fun v => evA v (x k)) h; rw [e1.2, e2.2] at h1; exact hri h1.symm)
    | (have h1 := congrArg (fun v => evA v (x k)) h; rw [e2.2, e1.2] at h1; exact hri h1)
private theorem cntE (hx : Function.Injective x) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {r : Fin 4 → F} (hri : r i ≠ r j) (hrik : r i ≠ r k) (hrjk : r j ≠ r k) :
    3 * Fintype.card F ^ 2 ≤ #(univ.filter fun uv : (F × F) × (F × F) => ∃ m n, m ∈ triA i j k ∧ n ∈ triA i j k ∧ m ≠ n ∧
        evA uv.2 (x m) = r n ∧ evA uv.2 (x n) = r m) := by
  classical
  refine le_trans (b := #(univ : Finset ((F × F) × Fin 3))) ?_ ?_
  · rw [card_univ]; have hcard : Fintype.card ((F × F) × Fin 3) = 3 * Fintype.card F ^ 2 := by
      simp [Fintype.card_prod, pow_two]; ring
    rw [hcard]
  · apply Finset.card_le_card_of_injOn (fun d : (F × F) × Fin 3 => (d.1, vp x i j k r d.2))
    · intro d _; refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩; obtain ⟨hm, hn, hmn⟩ := mnS hij hik hjk d.2
      obtain ⟨e1, e2⟩ := vpS hx hij hik hjk r d.2; exact ⟨(mnA i j k d.2).1, (mnA i j k d.2).2, hm, hn, hmn, e1, e2⟩
    · intro d _ d' _ h; obtain ⟨hu, hv⟩ := Prod.mk.inj h; have hp : d.2 = d'.2 := by
        by_contra hne; exact vpN hx hij hik hjk hri hrik hrjk hne hv
      exact Prod.ext hu hp
private theorem cntA (hx : Function.Injective x) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (c : F) {r : Fin 4 → F}
    (hri : r i ≠ r j) (hrik : r i ≠ r k) (hrjk : r j ≠ r k) (hq : 4 ≤ Fintype.card F) :
    7 * Fintype.card F ^ 2 - 12 * Fintype.card F + 6 ≤ #(univ.filter fun uv : (F × F) × (F × F) => ∃ m n, m ∈ triA i j k ∧
        n ∈ triA i j k ∧ m ≠ n ∧ (evA uv.1 (x m) = c ∨ evA uv.2 (x m) = r n) ∧
        (evA uv.1 (x n) = c ∨ evA uv.2 (x n) = r m)) := by
  classical
  set q := Fintype.card F with hqdef; have h1 : Fintype.card {m : Fin 4 // m ∈ triA i j k} = 3 := by
    rw [Fintype.card_coe]; simp [triA, hij, hik, hjk]
  have h2 : Fintype.card {s : F // s ≠ 0} = q - 1 := by
    rw [Fintype.card_subtype_compl]; simp [← hqdef]
  have h3 : Fintype.card {t : F // t ∉ ({x i, x j, x k} : Finset F)} = q - 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]; simp [hx.ne hij, hx.ne hik, hx.ne hjk, ← hqdef]
  have h4 : Fintype.card {a : F // a ≠ c} = q - 1 := by
    rw [Fintype.card_subtype_compl]; simp [← hqdef]
  refine le_trans (b := #(univ : Finset (domA x i j k c))) ?_ ?_
  · rw [card_univ]; have hcard : Fintype.card (domA x i j k c)
        = q ^ 2 + 3 * (q - 1) * q + ((q - 3) * (q - 1) + (q - 1)) * 3 := by
      simp only [domA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, h1, h2, h3, h4]
      ring
    rw [hcard]; obtain ⟨t, ht⟩ : ∃ t, q = t + 4 := ⟨q - 4, by omega⟩; exact le_of_eq (by
      rw [ht]; show 7 * (t + 4) ^ 2 - 12 * (t + 4) + 6 =
        (t + 4) ^ 2 + 3 * (t + 3) * (t + 4) + ((t + 1) * (t + 3) + (t + 3)) * 3
      ring_nf; omega)
  · apply Finset.card_le_card_of_injOn (fun d : domA x i j k c => match d with
        | Sum.inl v => ((c, 0), v)
        | Sum.inr (Sum.inl (⟨k0, _⟩, ⟨s, _⟩, t)) => ((c - s * x k0, s), (r k0 - t * x (nxtA i j k k0), t))
        | Sum.inr (Sum.inr (Sum.inl (⟨t, _⟩, ⟨s, _⟩), p)) => ((c - s * t, s), vp x i j k r p)
        | Sum.inr (Sum.inr (Sum.inr ⟨a, _⟩, p)) => ((a, 0), vp x i j k r p))
    · intro d _; refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩; obtain (v | ⟨⟨k0, hk0⟩, ⟨s, hs⟩, t⟩ |
        ⟨(⟨⟨t, ht⟩, ⟨s, hs⟩⟩ | ⟨a, ha⟩), p⟩) := d
      · dsimp only []; exact ⟨i, j, by simp, by simp, hij, Or.inl (by dsimp only [evA]; ring),
          Or.inl (by dsimp only [evA]; ring)⟩
      · dsimp only []; exact ⟨k0, nxtA i j k k0, hk0, (nxtS hij hik hjk hk0).1, (nxtS hij hik hjk hk0).2.symm,
          Or.inl (by dsimp only [evA]; ring), Or.inr (by dsimp only [evA]; ring)⟩
      · dsimp only []; exact ⟨(mnA i j k p).1, (mnA i j k p).2, (mnS hij hik hjk p).1, (mnS hij hik hjk p).2.1,
          (mnS hij hik hjk p).2.2, Or.inr (vpS hx hij hik hjk r p).1, Or.inr (vpS hx hij hik hjk r p).2⟩
      · dsimp only []; exact ⟨(mnA i j k p).1, (mnA i j k p).2, (mnS hij hik hjk p).1, (mnS hij hik hjk p).2.1,
          (mnS hij hik hjk p).2.2, Or.inr (vpS hx hij hik hjk r p).1, Or.inr (vpS hx hij hik hjk r p).2⟩
    · intro d _ d' _ h; obtain (v | ⟨⟨k0, hk0⟩, ⟨s, hs⟩, t⟩ | ⟨(⟨⟨t, ht⟩, ⟨s, hs⟩⟩ | ⟨a, ha⟩), p⟩) := d <;>
      obtain (v' | ⟨⟨k0', hk0'⟩, ⟨s', hs'⟩, t'⟩ | ⟨(⟨⟨t', ht'⟩, ⟨s', hs'⟩⟩ | ⟨a', ha'⟩), p'⟩) := d' <;>
      dsimp only [] at h <;> obtain ⟨hu, hv⟩ := Prod.mk.inj h <;> have hslope := congrArg Prod.snd hu <;>
      have hfst := congrArg Prod.fst hu <;> dsimp only [] at hslope hfst <;> first
        | exact absurd hslope.symm hs'
        | exact absurd hslope hs
        | exact absurd hfst.symm ha'
        | exact absurd hfst ha
        | exact congrArg Sum.inl hv
        | (have h1 : s * x k0 = s * x k0' := by
             linear_combination -hfst - x k0' * hslope
           have hk0eq : k0 = k0' := hx (mul_left_cancel₀ hs h1); have hteq : t = t' := congrArg Prod.snd hv
           subst hk0eq; subst hslope; subst hteq; rfl)
        | (have h1 : s * t = s * t' := by
             linear_combination -hfst - t' * hslope
           have hteq : t = t' := mul_left_cancel₀ hs h1; have hpeq : p = p' := by
             by_contra hne; exact vpN hx hij hik hjk hri hrik hrjk hne hv
           subst hteq; subst hslope; subst hpeq; rfl)
        | (have h1 : s * x k0 = s * t' := by
             linear_combination -hfst - t' * hslope
           have hxt : x k0 = t' := mul_left_cancel₀ hs h1; have hxmem : x k0 ∈ ({x i, x j, x k} : Finset F) := by
             rcases (show k0 = i ∨ k0 = j ∨ k0 = k by simpa [triA] using hk0) with rfl | rfl | rfl <;> simp
           rw [hxt] at hxmem; exact absurd hxmem ht')
        | (have h1 : s * t = s * x k0' := by
             linear_combination -hfst - x k0' * hslope
           have hxt : t = x k0' := mul_left_cancel₀ hs h1; have hxmem : x k0' ∈ ({x i, x j, x k} : Finset F) := by
             rcases (show k0' = i ∨ k0' = j ∨ k0' = k by simpa [triA] using hk0') with rfl | rfl | rfl <;> simp
           rw [← hxt] at hxmem; exact absurd hxmem ht)
        | (have hpeq : p = p' := by
             by_contra hne; exact vpN hx hij hik hjk hri hrik hrjk hne hv
           subst hfst; subst hpeq; rfl)
private def psi (x : Fin 4 → F) (Φα Φβ : F × F) (m : Fin 4) : F × F := Φα + ((x 0 + x 1 + x 2 + x 3) - x m) • Φβ
private theorem trp (hx : Function.Injective x) {Φα Φβ : F × F}
    (hΦ : ∀ a b : F, a • Φα + b • Φβ = 0 → a = 0 ∧ b = 0) (t2 : F) :
    ∃ (i j k : Fin 4) (r : Fin 4 → F), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ r i ≠ r j ∧ r i ≠ r k ∧ r j ≠ r k ∧
      ∀ m, m = i ∨ m = j ∨ m = k → (psi x Φα Φβ m).1 * r m + (psi x Φα Φβ m).2 * (1 + t2 * r m) = 0 := by
  set τ : Fin 4 → F := fun m => (x 0 + x 1 + x 2 + x 3) - x m with hτdef
  set ψ : Fin 4 → F × F := fun m => psi x Φα Φβ m with hψdef; have hψ : ∀ m, ψ m = Φα + τ m • Φβ := fun m => rfl
  have hψne : ∀ m, ψ m ≠ 0 := by
    intro m hm; exact one_ne_zero (hΦ 1 (τ m) (by rw [one_smul, ← hψ m]; exact hm)).1
  have hψind : ∀ {m n : Fin 4}, m ≠ n → ∀ a b : F, a • ψ m + b • ψ n = 0 → a = 0 ∧ b = 0 := by
    intro m n hmn a b h; have h2 : (a + b) • Φα + (a * τ m + b * τ n) • Φβ = 0 := by
      have heq : (a + b) • Φα + (a * τ m + b * τ n) • Φβ = a • ψ m + b • ψ n := by
        rw [hψ m, hψ n]; module
      rw [heq]; exact h
    obtain ⟨hab, htau⟩ := hΦ _ _ h2; have ha : a = 0 := by
      have h1 : a * (τ m - τ n) = 0 := by
        linear_combination htau - τ n * hab
      exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr (tau_ne hx hmn))
    exact ⟨ha, by linear_combination hab - ha⟩
  set cf : Fin 4 → F := fun m => (ψ m).1 + t2 * (ψ m).2 with hcfdef
  have hcf : ∀ m, cf m = (Φα.1 + t2 * Φα.2) + τ m * (Φβ.1 + t2 * Φβ.2) := by
    intro m; show (ψ m).1 + t2 * (ψ m).2 = _; rw [hψ m]; change (Φα.1 + τ m * Φβ.1) + t2 * (Φα.2 + τ m * Φβ.2) = _; ring
  have hcf_unique : ∀ {m n : Fin 4}, m ≠ n → cf m = 0 → cf n ≠ 0 := by
    intro m n hmn hm hn; rw [hcf m] at hm; rw [hcf n] at hn; have hB : Φβ.1 + t2 * Φβ.2 = 0 := by
      have h1 : (τ m - τ n) * (Φβ.1 + t2 * Φβ.2) = 0 := by
        linear_combination hm - hn
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (tau_ne hx hmn))
    have hA : Φα.1 + t2 * Φα.2 = 0 := by
      linear_combination hm - τ m * hB
    have hcombo : (-Φβ.2) • Φα + Φα.2 • Φβ = 0 := by
      apply Prod.ext
      · change -Φβ.2 * Φα.1 + Φα.2 * Φβ.1 = 0; linear_combination -Φβ.2 * hA + Φα.2 * hB
      · change -Φβ.2 * Φα.2 + Φα.2 * Φβ.2 = 0; ring
    obtain ⟨h1, h2⟩ := hΦ _ _ hcombo; have hΦα : Φα = 0 :=
      Prod.ext (by change Φα.1 = 0; linear_combination hA - t2 * h2) h2
    exact one_ne_zero (hΦ 1 0 (by simp [hΦα])).1
  obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ : ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ cf i ≠ 0 ∧ cf j ≠ 0 ∧ cf k ≠ 0 := by
    by_cases h0 : cf 0 = 0 <;> by_cases h1 : cf 1 = 0 <;> by_cases h2 : cf 2 = 0 <;> by_cases h3 : cf 3 = 0 <;> first
      | exact absurd h1 (hcf_unique (by decide : (0 : Fin 4) ≠ 1) h0)
      | exact absurd h2 (hcf_unique (by decide : (0 : Fin 4) ≠ 2) h0)
      | exact absurd h3 (hcf_unique (by decide : (0 : Fin 4) ≠ 3) h0)
      | exact absurd h2 (hcf_unique (by decide : (1 : Fin 4) ≠ 2) h1)
      | exact absurd h3 (hcf_unique (by decide : (1 : Fin 4) ≠ 3) h1)
      | exact absurd h3 (hcf_unique (by decide : (2 : Fin 4) ≠ 3) h2)
      | exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h2⟩
      | exact ⟨0, 1, 3, by decide, by decide, by decide, h0, h1, h3⟩
      | exact ⟨0, 2, 3, by decide, by decide, by decide, h0, h2, h3⟩
      | exact ⟨1, 2, 3, by decide, by decide, by decide, h1, h2, h3⟩
  set r : Fin 4 → F := fun m => -(ψ m).2 / cf m with hrdef; have hroot : ∀ m, cf m ≠ 0 →
      (ψ m).1 * r m + (ψ m).2 * (1 + t2 * r m) = 0 := by
    intro m hm; show (ψ m).1 * (-(ψ m).2 / cf m) + (ψ m).2 * (1 + t2 * (-(ψ m).2 / cf m)) = 0; field_simp
    have hcfm : cf m = (ψ m).1 + t2 * (ψ m).2 := rfl; linear_combination (ψ m).2 * hcfm
  have hrne : ∀ {m n : Fin 4}, m ≠ n → cf m ≠ 0 → cf n ≠ 0 → r m ≠ r n := by
    intro m n hmn hm hn hreq; have em := hroot m hm; have en := hroot n hn; rw [hreq] at em; by_cases hr0 : r n = 0
    · rw [hr0] at em en; simp at em en; have hcombo : (ψ n).1 • ψ m + (-(ψ m).1) • ψ n = 0 := by
        apply Prod.ext
        · change (ψ n).1 * (ψ m).1 + -(ψ m).1 * (ψ n).1 = 0; ring
        · change (ψ n).1 * (ψ m).2 + -(ψ m).1 * (ψ n).2 = 0; rw [em, en]; ring
      have hb := (hψind hmn _ _ hcombo).2; exact hψne m (Prod.ext (by change (ψ m).1 = 0; linear_combination -hb) em)
    · have hfst : (ψ n).2 * (ψ m).1 - (ψ m).2 * (ψ n).1 = 0 := by
        have h1 : r n * ((ψ n).2 * (ψ m).1 - (ψ m).2 * (ψ n).1) = 0 := by
          linear_combination (ψ n).2 * em - (ψ m).2 * en
        exact (mul_eq_zero.mp h1).resolve_left hr0
      have hcombo : (ψ n).2 • ψ m + (-(ψ m).2) • ψ n = 0 := by
        apply Prod.ext
        · change (ψ n).2 * (ψ m).1 + -(ψ m).2 * (ψ n).1 = 0; linear_combination hfst
        · change (ψ n).2 * (ψ m).2 + -(ψ m).2 * (ψ n).2 = 0; ring
      obtain ⟨ha, hb⟩ := hψind hmn _ _ hcombo; have hm2 : (ψ m).2 = 0 := by linear_combination -hb
      rw [hm2] at em; simp at em; have hm1 : (ψ m).1 = 0 := em.resolve_right hr0; exact hψne m (Prod.ext hm1 hm2)
  exact ⟨i, j, k, r, hij, hik, hjk, hrne hij hi hj, hrne hik hi hk, hrne hjk hj hk, fun m hm => by
      rcases hm with rfl | rfl | rfl
      · exact hroot _ hi
      · exact hroot _ hj
      · exact hroot _ hk⟩
private theorem cls (hInd : Ind α β) (hdtα : dt α = 0) (hdtβ : dt β = 0)
    (hC : α 0 * β 3 + α 3 * β 0 - α 1 * β 2 - α 2 * β 1 = 0) :
    (∃ z : F × F, z ≠ 0 ∧ z.2 * α 0 = z.1 * α 1 ∧ z.2 * α 2 = z.1 * α 3 ∧ z.2 * β 0 = z.1 * β 1 ∧ z.2 * β 2 = z.1 * β 3) ∨
    (∃ w : F × F, w ≠ 0 ∧ w.2 * α 0 = w.1 * α 2 ∧ w.2 * α 1 = w.1 * α 3 ∧
      w.2 * β 0 = w.1 * β 2 ∧ w.2 * β 1 = w.1 * β 3) := by
  have hda : α 0 * α 3 - α 1 * α 2 = 0 := hdtα; have hdb : β 0 * β 3 - β 1 * β 2 = 0 := hdtβ; set a := α 0 with ha
  set b := α 1 with hb; set c := α 2 with hc; set d := α 3 with hd; set e := β 0 with he; set f := β 1 with hf
  set g := β 2 with hg; set h := β 3 with hh; by_cases hab : a = 0 ∧ b = 0 <;> by_cases hac : a = 0 ∧ c = 0
  · have hdne : d ≠ 0 := by
      intro hd0; exact hInd.ne_zero_left (funext fun i => by
        fin_cases i <;> simp [← ha, ← hb, ← hc, ← hd, hab.1, hab.2, hac.2, hd0])
    have he0 : e = 0 := by
      have h1 : d * e = 0 := by
        linear_combination hC - h * hab.1 + g * hab.2 + f * hac.2
      exact (mul_eq_zero.mp h1).resolve_left hdne
    have hfg : f * g = 0 := by linear_combination -hdb + h * he0
    rcases mul_eq_zero.mp hfg with hf0 | hg0
    · exact Or.inr ⟨(0, d), fun hz => hdne (congrArg Prod.snd hz), by simp [hab.1, hac.2], by simp [hab.2], by simp [he0],
        by simp [hf0]⟩
    · exact Or.inl ⟨(0, d), fun hz => hdne (congrArg Prod.snd hz), by simp [hab.1, hab.2], by simp [hac.2], by simp [he0],
        by simp [hg0]⟩
  · have hcne : c ≠ 0 := fun hc0 => hac ⟨hab.1, hc0⟩; have hC' : d * e - c * f = 0 := by
      linear_combination hC - h * hab.1 + g * hab.2
    have hkey : e * (d * g - c * h) = 0 := by
      linear_combination g * hC' - c * hdb
    by_cases he0 : e = 0
    · have hf0 : f = 0 := by
        have h1 : c * f = 0 := by linear_combination -hC' + d * he0
        exact (mul_eq_zero.mp h1).resolve_left hcne
      exact Or.inr ⟨(0, c), fun hz => hcne (congrArg Prod.snd hz),
        by simp [hab.1], by simp [hab.2], by simp [he0], by simp [hf0]⟩
    · have hdg : d * g = c * h := by
        have h1 := (mul_eq_zero.mp hkey).resolve_left he0; linear_combination h1
      exact Or.inl ⟨(c, d), fun hz => hcne (congrArg Prod.fst hz),
        by simp [hab.1, hab.2], by ring, by linear_combination hC', hdg⟩
  · have hbne : b ≠ 0 := fun hb0 => hab ⟨hac.1, hb0⟩; have hC' : d * e - b * g = 0 := by
      linear_combination hC - h * hac.1 + f * hac.2
    have hkey : e * (b * h - d * f) = 0 := by
      linear_combination b * hdb - f * hC'
    by_cases he0 : e = 0
    · have hg0 : g = 0 := by
        have h1 : b * g = 0 := by linear_combination -hC' + d * he0
        exact (mul_eq_zero.mp h1).resolve_left hbne
      exact Or.inl ⟨(0, b), fun hz => hbne (congrArg Prod.snd hz),
        by simp [hac.1], by simp [hac.2], by simp [he0], by simp [hg0]⟩
    · have hbh : b * h = d * f := by
        have h1 := (mul_eq_zero.mp hkey).resolve_left he0; linear_combination h1
      exact Or.inr ⟨(b, d), fun hz => hbne (congrArg Prod.fst hz),
        by simp [hac.1, hac.2], by ring, by linear_combination hC', by linear_combination -hbh⟩
  · have hane : a ≠ 0 := by
      intro ha0; have hbne : b ≠ 0 := fun hb0 => hab ⟨ha0, hb0⟩; have hcne : c ≠ 0 := fun hc0 => hac ⟨ha0, hc0⟩
      have h1 : b * c = 0 := by linear_combination -hda + d * ha0
      exact mul_ne_zero hbne hcne h1
    have hPR : (b * e - a * f) * (c * e - a * g) = 0 := by
      linear_combination -a ^ 2 * hdb + a * e * hC - e ^ 2 * hda
    have hQ : c * (b * e - a * f) = a * (b * g - a * h) := by
      linear_combination a * hC - e * hda
    have hS : b * (c * e - a * g) = a * (c * f - a * h) := by
      linear_combination a * hC - e * hda
    by_cases hP : b * e - a * f = 0
    · have hbg : b * g = a * h := by
        rw [hP, mul_zero] at hQ; have h1 := (mul_eq_zero.mp hQ.symm).resolve_left hane; linear_combination h1
      exact Or.inl ⟨(a, b), fun hz => hane (congrArg Prod.fst hz),
        by ring, by linear_combination -hda, by linear_combination hP, hbg⟩
    · have hR : c * e - a * g = 0 := (mul_eq_zero.mp hPR).resolve_left hP; have hcf : c * f = a * h := by
        rw [hR, mul_zero] at hS; have h1 := (mul_eq_zero.mp hS.symm).resolve_left hane; linear_combination h1
      exact Or.inr ⟨(a, c), fun hz => hane (congrArg Prod.fst hz),
        by ring, by linear_combination -hda, by linear_combination hR, hcf⟩
private def phi (z : F × F) (E : Fin 4 → F) : F × F :=
  if z.1 ≠ 0 then (E 0 / z.1, E 2 / z.1) else (E 1 / z.2, E 3 / z.2)
private theorem perA (hx : Function.Injective x) (hInd : Ind α β) (hq : 4 ≤ Fintype.card F) {z : F × F} (hz : z ≠ 0)
    (hzα : z.2 * α 0 = z.1 * α 1 ∧ z.2 * α 2 = z.1 * α 3) (hzβ : z.2 * β 0 = z.1 * β 1 ∧ z.2 * β 2 = z.1 * β 3) :
    3 * Fintype.card F ^ 2 ≤ #(goodUnion x α β θ) ∧ (z.1 + θ.1 * z.2 ≠ 0 →
      7 * Fintype.card F ^ 2 - 12 * Fintype.card F + 6 ≤ #(goodUnion x α β θ)) := by
  classical
  have hrecon : ∀ E : Fin 4 → F, z.2 * E 0 = z.1 * E 1 ∧ z.2 * E 2 = z.1 * E 3 →
      E 0 = z.1 * (phi z E).1 ∧ E 1 = z.2 * (phi z E).1 ∧ E 2 = z.1 * (phi z E).2 ∧ E 3 = z.2 * (phi z E).2 := by
    intro E hE; by_cases hz1 : z.1 ≠ 0
    · unfold phi; rw [if_pos hz1]; dsimp only []; refine ⟨by rw [← mul_div_assoc, eq_div_iff hz1]; ring,
        by rw [← mul_div_assoc, eq_div_iff hz1]; linear_combination -hE.1, by rw [← mul_div_assoc, eq_div_iff hz1]; ring,
        by rw [← mul_div_assoc, eq_div_iff hz1]; linear_combination -hE.2⟩
    · have hz1' : z.1 = 0 := not_not.mp hz1; have hz2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext hz1' h2)
      have hE0 : E 0 = 0 := by
        have h1 : z.2 * E 0 = 0 := by rw [hE.1, hz1']; simp
        exact (mul_eq_zero.mp h1).resolve_left hz2
      have hE2 : E 2 = 0 := by
        have h1 : z.2 * E 2 = 0 := by rw [hE.2, hz1']; simp
        exact (mul_eq_zero.mp h1).resolve_left hz2
      unfold phi; rw [if_neg hz1]; dsimp only []; refine ⟨by simp [hE0, hz1'],
        by rw [← mul_div_assoc, eq_div_iff hz2]; ring, by simp [hE2, hz1'], by rw [← mul_div_assoc, eq_div_iff hz2]; ring⟩
  have hphi_tab : ∀ k, phi z (tab x α β k) = psi x (phi z α) (phi z β) k := by
    intro k; by_cases hz1 : z.1 ≠ 0
    · unfold phi psi tab; rw [if_pos hz1, if_pos hz1, if_pos hz1]; apply Prod.ext
      · change (α 0 + ((x 0 + x 1 + x 2 + x 3) - x k) * β 0) / z.1 =
          α 0 / z.1 + ((x 0 + x 1 + x 2 + x 3) - x k) * (β 0 / z.1)
        field_simp
      · change (α 2 + ((x 0 + x 1 + x 2 + x 3) - x k) * β 2) / z.1 =
          α 2 / z.1 + ((x 0 + x 1 + x 2 + x 3) - x k) * (β 2 / z.1)
        field_simp
    · unfold phi psi tab; rw [if_neg hz1, if_neg hz1, if_neg hz1]; apply Prod.ext
      · change (α 1 + ((x 0 + x 1 + x 2 + x 3) - x k) * β 1) / z.2 =
          α 1 / z.2 + ((x 0 + x 1 + x 2 + x 3) - x k) * (β 1 / z.2)
        field_simp
      · change (α 3 + ((x 0 + x 1 + x 2 + x 3) - x k) * β 3) / z.2 =
          α 3 / z.2 + ((x 0 + x 1 + x 2 + x 3) - x k) * (β 3 / z.2)
        field_simp
  have hphi_ind : ∀ a b : F, a • phi z α + b • phi z β = 0 → a = 0 ∧ b = 0 := by
    intro a b h; apply hInd; have hα := hrecon α hzα; have hβ := hrecon β hzβ
    have h1 : a * (phi z α).1 + b * (phi z β).1 = 0 := congrArg Prod.fst h
    have h2 : a * (phi z α).2 + b * (phi z β).2 = 0 := congrArg Prod.snd h
    funext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    · change a * α 0 + b * β 0 = 0; rw [hα.1, hβ.1]; linear_combination z.1 * h1
    · change a * α 1 + b * β 1 = 0; rw [hα.2.1, hβ.2.1]; linear_combination z.2 * h1
    · change a * α 2 + b * β 2 = 0; rw [hα.2.2.1, hβ.2.2.1]; linear_combination z.1 * h2
    · change a * α 3 + b * β 3 = 0; rw [hα.2.2.2, hβ.2.2.2]; linear_combination z.2 * h2
  obtain ⟨i, j, k, r, hij, hik, hjk, hri, hrik, hrjk, hroot⟩ := trp hx hphi_ind θ.2
  have htabcond : ∀ m, z.2 * (tab x α β m) 0 = z.1 * (tab x α β m) 1 ∧
      z.2 * (tab x α β m) 2 = z.1 * (tab x α β m) 3 := by
    intro m; simp only [tab, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; constructor
    · linear_combination hzα.1 + ((x 0 + x 1 + x 2 + x 3) - x m) * hzβ.1
    · linear_combination hzα.2 + ((x 0 + x 1 + x 2 + x 3) - x m) * hzβ.2
  have hfac : ∀ (m : Fin 4) (P : F × F), gv θ.1 θ.2 (tab x α β m) P.1 P.2 = (z.1 * P.1 + z.2 * (1 + θ.1 * P.1)) *
        ((phi z (tab x α β m)).1 * P.2 + (phi z (tab x α β m)).2 * (1 + θ.2 * P.2)) := by
    intro m P; obtain ⟨h0, h1, h2, h3⟩ := hrecon _ (htabcond m); unfold gv
    linear_combination (P.2 * P.1) * h0 + (P.2 * (1 + θ.1 * P.1)) * h1 + ((1 + θ.2 * P.2) * P.1) * h2 +
      ((1 + θ.2 * P.2) * (1 + θ.1 * P.1)) * h3
  have hZ1 : ∀ {m : Fin 4} (P : F × F), z.1 * P.1 + z.2 * (1 + θ.1 * P.1) = 0 → P ∈ Zs θ.1 θ.2 (tab x α β m) := by
    intro m P hP; rw [mem_Zs, hfac m P, hP, zero_mul]
  have hZ2 : ∀ {m : Fin 4}, m = i ∨ m = j ∨ m = k → ∀ P : F × F, P.2 = r m → P ∈ Zs θ.1 θ.2 (tab x α β m) := by
    intro m hm P hP; have hL : (phi z (tab x α β m)).1 * P.2 + (phi z (tab x α β m)).2 * (1 + θ.2 * P.2) = 0 := by
      rw [hP, hphi_tab m]; exact hroot m hm
    rw [mem_Zs, hfac m P, hL, mul_zero]
  have hEvSub : ∀ {m n : Fin 4}, m ≠ n → Ev x α β θ m n ⊆ goodUnion x α β θ := by
    intro m n hmn uv huv; rw [goodUnion_eq_biUnion]; rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact mem_biUnion.mpr ⟨(m, n), by simp [pairs4, hlt], huv⟩
    · exact mem_biUnion.mpr ⟨(n, m), by simp [pairs4, hgt], by
        rw [← Ev_symm m n]; exact huv⟩
  have hgood : ∀ uv : (F × F) × (F × F), (∃ m n, (m = i ∨ m = j ∨ m = k) ∧ (n = i ∨ n = j ∨ n = k) ∧ m ≠ n ∧
        (z.1 * evA uv.1 (x m) + z.2 * (1 + θ.1 * evA uv.1 (x m)) = 0 ∨ evA uv.2 (x m) = r n) ∧
        (z.1 * evA uv.1 (x n) + z.2 * (1 + θ.1 * evA uv.1 (x n)) = 0 ∨ evA uv.2 (x n) = r m)) →
      uv ∈ goodUnion x α β θ := by
    intro uv ⟨m, n, hm, hn, hmn, h1, h2⟩; apply hEvSub hmn; rw [mem_Ev]; constructor
    · rcases h1 with h | h
      · exact hZ1 (pt uv (x m)) h
      · exact hZ2 hn (pt uv (x m)) h
    · rcases h2 with h | h
      · exact hZ1 (pt uv (x n)) h
      · exact hZ2 hm (pt uv (x n)) h
  have hmem_triple : ∀ {m : Fin 4}, m ∈ triA i j k → m = i ∨ m = j ∨ m = k := by
    intro m hm; simpa [triA] using hm
  constructor
  · refine le_trans (cntE hx hij hik hjk hri hrik hrjk) (Finset.card_le_card ?_)
    intro uv huv; simp only [mem_filter, mem_univ, true_and] at huv; obtain ⟨m, n, hm, hn, hmn, h1, h2⟩ := huv
    exact hgood uv ⟨m, n, hmem_triple hm, hmem_triple hn, hmn, Or.inr h1, Or.inr h2⟩
  · intro hcoeff; set c : F := -z.2 / (z.1 + θ.1 * z.2) with hcdef; have hc : z.1 * c + z.2 * (1 + θ.1 * c) = 0 := by
      rw [show z.1 * c + z.2 * (1 + θ.1 * c) = z.2 + (z.1 + θ.1 * z.2) * c by ring, hcdef, ← mul_div_assoc,
        mul_div_cancel_left₀ _ hcoeff, add_neg_cancel]
    refine le_trans (cntA hx hij hik hjk c hri hrik hrjk hq) (Finset.card_le_card ?_)
    intro uv huv; simp only [mem_filter, mem_univ, true_and] at huv; obtain ⟨m, n, hm, hn, hmn, h1, h2⟩ := huv
    refine hgood uv ⟨m, n, hmem_triple hm, hmem_triple hn, hmn, ?_, ?_⟩
    · rcases h1 with h | h
      · exact Or.inl (by rw [h]; exact hc)
      · exact Or.inr h
    · rcases h2 with h | h
      · exact Or.inl (by rw [h]; exact hc)
      · exact Or.inr h
private theorem asmK (hx : Function.Injective x) (hInd : Ind α β) (hq : 4 ≤ Fintype.card F) {z : F × F} (hz : z ≠ 0)
    (hzα : z.2 * α 0 = z.1 * α 1 ∧ z.2 * α 2 = z.1 * α 3) (hzβ : z.2 * β 0 = z.1 * β 1 ∧ z.2 * β 2 = z.1 * β 3) :
    Gq (Fintype.card F) ≤ ∑ θ : F × F, #(goodUnion x α β θ) := by
  classical
  set q := Fintype.card F with hqdef; set E : Finset (F × F) := univ.filter (fun θ => z.1 + θ.1 * z.2 = 0) with hEdef
  have hEcard : #E ≤ q := by
    by_cases hz2 : z.2 = 0
    · have hz1 : z.1 ≠ 0 := fun h1 => hz (Prod.ext h1 hz2); have hE : E = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro θ hθ; simp only [hEdef, mem_filter, mem_univ, true_and] at hθ
        rw [hz2, mul_zero, add_zero] at hθ; exact hz1 hθ
      rw [hE]; simp
    · refine le_trans (b := #(univ : Finset F)) ?_ (by simp [hqdef]); apply Finset.card_le_card_of_injOn Prod.snd
      · intro θ _; exact mem_univ _
      · intro θ hθ θ' hθ' h; simp only [Finset.mem_coe, hEdef, mem_filter, mem_univ, true_and] at hθ hθ'
        have h1 : θ.1 = θ'.1 := by
          have h2 : θ.1 * z.2 = θ'.1 * z.2 := by
            linear_combination hθ - hθ'
          exact mul_right_cancel₀ hz2 h2
        exact Prod.ext h1 h
  have hper : ∀ θ : F × F, 3 * q ^ 2 ≤ #(goodUnion x α β θ) ∧
      (θ ∉ E → 7 * q ^ 2 - 12 * q + 6 ≤ #(goodUnion x α β θ)) := by
    intro θ; obtain ⟨h1, h2⟩ := perA hx hInd hq hz hzα hzβ (θ := θ); refine ⟨h1, fun hθ => h2 ?_⟩
    simp only [hEdef, mem_filter, mem_univ, true_and] at hθ; exact hθ
  have hsum : #E * (3 * q ^ 2) + (q ^ 2 - #E) * (7 * q ^ 2 - 12 * q + 6) ≤ ∑ θ : F × F, #(goodUnion x α β θ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun θ : F × F => z.1 + θ.1 * z.2 = 0)
      (fun θ => #(goodUnion x α β θ))
    rw [← hEdef] at hsplit; have hEsum : #E * (3 * q ^ 2) ≤ ∑ θ ∈ E, #(goodUnion x α β θ) := by
      have h := Finset.card_nsmul_le_sum E (fun θ => #(goodUnion x α β θ)) (3 * q ^ 2) (fun θ _ => (hper θ).1)
      simpa [smul_eq_mul] using h
    have hEcsum : (q ^ 2 - #E) * (7 * q ^ 2 - 12 * q + 6) ≤ ∑ θ ∈ univ.filter (fun θ : F × F => ¬ z.1 + θ.1 * z.2 = 0),
          #(goodUnion x α β θ) := by
      have hcard : #(univ.filter (fun θ : F × F => ¬ z.1 + θ.1 * z.2 = 0)) = q ^ 2 - #E := by
        have h := card_filter_add_card_filter_not (s := (univ : Finset (F × F))) (p := fun θ : F × F => z.1 + θ.1 * z.2 = 0)
        rw [← hEdef] at h; simp only [card_univ, Fintype.card_prod, ← hqdef] at h; have hqq : q ^ 2 = q * q := by ring
        omega
      rw [← hcard]; have h := Finset.card_nsmul_le_sum (univ.filter (fun θ : F × F => ¬ z.1 + θ.1 * z.2 = 0))
        (fun θ => #(goodUnion x α β θ)) (7 * q ^ 2 - 12 * q + 6) (fun θ hθ => (hper θ).2 (by
          simp only [mem_filter, mem_univ, true_and] at hθ; simp only [hEdef, mem_filter, mem_univ, true_and]; exact hθ))
      simpa [smul_eq_mul] using h
    omega
  have hG : Gq q ≤ q * (3 * q ^ 2) + (q ^ 2 - q) * (7 * q ^ 2 - 12 * q + 6) := by
    obtain ⟨t, ht⟩ : ∃ t, q = t + 4 := ⟨q - 4, by omega⟩; rw [ht]; unfold Gq
    simp only [show t + 4 - 1 = t + 3 from rfl, show t + 4 - 2 = t + 2 from rfl]
    zify [show t + 4 ≤ (t + 4) ^ 2 by nlinarith [sq_nonneg t],
      show 12 * (t + 4) ≤ 7 * (t + 4) ^ 2 by nlinarith [sq_nonneg t]]
    have htz : (0 : ℤ) ≤ t := by exact_mod_cast Nat.zero_le t
    nlinarith [sq_nonneg (t : ℤ), sq_nonneg ((t : ℤ) ^ 2), mul_nonneg htz (sq_nonneg (t : ℤ))]
  have hmono : q * (3 * q ^ 2) + (q ^ 2 - q) * (7 * q ^ 2 - 12 * q + 6) ≤
      #E * (3 * q ^ 2) + (q ^ 2 - #E) * (7 * q ^ 2 - 12 * q + 6) := by
    have hB : 3 * q ^ 2 ≤ 7 * q ^ 2 - 12 * q + 6 := by
      have h2 : 4 * q ^ 2 + 6 ≥ 12 * q := by
        obtain ⟨t, ht⟩ : ∃ t, q = t + 4 := ⟨q - 4, by omega⟩; rw [ht]; nlinarith [sq_nonneg t]
      omega
    have hqq : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q; have hq4 : 4 ≤ q := hq
    have hsub1 : 12 * q ≤ 7 * q ^ 2 + 6 := by
      obtain ⟨t, ht⟩ : ∃ t, q = t + 4 := ⟨q - 4, by omega⟩; rw [ht]; nlinarith [sq_nonneg t]
    zify [hqq, hsub1, le_trans hEcard hqq]; have hq4z : (4 : ℤ) ≤ q := by exact_mod_cast hq4
    have hEz : (#E : ℤ) ≤ q := by exact_mod_cast hEcard
    nlinarith [mul_nonneg (sub_nonneg.mpr hEz) (show (0 : ℤ) ≤ (7 * (q : ℤ) ^ 2 - 12 * q + 6) - 3 * q ^ 2 by
        nlinarith [sq_nonneg ((q : ℤ) - 2)])]
  exact le_trans hG (le_trans hmono hsum)
private def tr (E : Fin 4 → F) : Fin 4 → F := ![E 0, E 2, E 1, E 3]
private theorem IndTr (hInd : Ind α β) : Ind (tr α) (tr β) := by
  intro a b h; apply hInd; have h0 := congrFun h 0; have h1 := congrFun h 2; have h2 := congrFun h 1
  have h3 := congrFun h 3; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, tr] at h0 h1 h2 h3
  funext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;>
    first | exact h0 | exact h2 | exact h1 | exact h3
private theorem guTr (hx : Function.Injective x) (θ : F × F) : #(goodUnion x α β θ) =
      #(goodUnion x (tr α) (tr β) (θ.2, θ.1)) := by
  classical
  have hcore : ∀ (E : Fin 4 → F) (P : F × F), P ∈ Zs θ.1 θ.2 E ↔ (P.2, P.1) ∈ Zs θ.2 θ.1 (tr E) := by
    intro E P; rw [mem_Zs, mem_Zs]; unfold gv tr; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    constructor <;> intro h <;> linear_combination h
  have htab : ∀ n, tab x (tr α) (tr β) n = tr (tab x α β n) := by
    intro n; funext i; fin_cases i <;> simp [tab, tr, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  apply Finset.card_equiv (Equiv.prodComm (F × F) (F × F)); intro uv; rw [goodUnion_eq_biUnion, goodUnion_eq_biUnion]
  constructor
  · intro h; obtain ⟨p, hp, huv⟩ := mem_biUnion.mp h; refine mem_biUnion.mpr ⟨p, hp, ?_⟩; rw [mem_Ev] at huv ⊢
    rw [htab p.2, htab p.1]; exact ⟨(hcore _ _).mp huv.1, (hcore _ _).mp huv.2⟩
  · intro h; obtain ⟨p, hp, huv⟩ := mem_biUnion.mp h; refine mem_biUnion.mpr ⟨p, hp, ?_⟩; rw [mem_Ev] at huv ⊢
    rw [htab p.2, htab p.1] at huv; exact ⟨(hcore _ _).mpr huv.1, (hcore _ _).mpr huv.2⟩
private theorem assembly_A (hx : Function.Injective x) (hInd : Ind α β)
    (hndt : ndt0 x α β = 4) (hq : 4 ≤ Fintype.card F) : Gq (Fintype.card F) ≤ ∑ θ : F × F, #(goodUnion x α β θ) := by
  have hdt : ∀ k, dt (tab x α β k) = 0 := by
    have hcard : #(univ.filter (fun k : Fin 4 => dt (tab x α β k) = 0)) = 4 := hndt
    have huniv : univ.filter (fun k : Fin 4 => dt (tab x α β k) = 0) = univ := eq_univ_of_card _ (by rw [hcard]; simp)
    intro k; have hk : k ∈ univ.filter (fun k : Fin 4 => dt (tab x α β k) = 0) := by
      rw [huniv]; exact mem_univ k
    exact (mem_filter.mp hk).2
  have hquad : ∀ k, dt α + ((x 0 + x 1 + x 2 + x 3) - x k) * (α 0 * β 3 + α 3 * β 0 - α 1 * β 2 - α 2 * β 1) +
      ((x 0 + x 1 + x 2 + x 3) - x k) ^ 2 * dt β = 0 := by
    intro k; have h := hdt k; rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
      (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp, dt_combo] at h
    linear_combination h
  obtain ⟨hdtβ, hC, hdtα⟩ := three_roots (c0 := dt α) (c1 := α 0 * β 3 + α 3 * β 0 - α 1 * β 2 - α 2 * β 1) (c2 := dt β)
    (tau_ne hx (by decide : (0 : Fin 4) ≠ 1)) (tau_ne hx (by decide : (0 : Fin 4) ≠ 2))
    (tau_ne hx (by decide : (1 : Fin 4) ≠ 2)) (by linear_combination hquad 0) (by linear_combination hquad 1)
    (by linear_combination hquad 2)
  rcases cls hInd hdtα hdtβ hC with ⟨z, hz, hzα1, hzα2, hzβ1, hzβ2⟩ | ⟨w, hw, hwα1, hwα2, hwβ1, hwβ2⟩
  · exact asmK hx hInd hq hz ⟨hzα1, hzα2⟩ ⟨hzβ1, hzβ2⟩
  · have hsum := asmK (α := tr α) (β := tr β) hx (IndTr hInd) hq hw ⟨by simpa [tr] using hwα1, by simpa [tr] using hwα2⟩
      ⟨by simpa [tr] using hwβ1, by simpa [tr] using hwβ2⟩
    refine le_trans hsum (le_of_eq ?_); exact Fintype.sum_equiv (Equiv.prodComm F F)
      (fun θ' => #(goodUnion x (tr α) (tr β) θ')) (fun θ => #(goodUnion x α β θ)) (fun θ' => (guTr hx (θ'.2, θ'.1)).symm)
