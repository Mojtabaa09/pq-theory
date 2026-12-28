import ArkLibTest.Section4
-- Class A (dt ≡ 0 common-factor pencils): summed bound, §3 of the §4 proof.
open Finset
namespace FoldD1
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {x α β : Fin 4 → F}
private def RD (z : F × F) (E : Fin 4 → F) : Prop :=
  E 0 * z.1 + E 1 * z.2 = 0 ∧ E 2 * z.1 + E 3 * z.2 = 0
private def CD (z : F × F) (E : Fin 4 → F) : Prop :=
  z.1 * E 0 + z.2 * E 2 = 0 ∧ z.1 * E 1 + z.2 * E 3 = 0
private theorem classify_core {a b : Fin 4 → F} (ha3 : a 3 ≠ 0)
    (hda : dt a = 0) (hdb : dt b = 0) (hdab : dt (a + b) = 0) :
    (∃ z : F × F, z ≠ 0 ∧ RD z a ∧ RD z b) ∨
    (∃ z : F × F, z ≠ 0 ∧ CD z a ∧ CD z b) := by
  simp only [dt, Pi.add_apply] at hda hdb hdab
  have hP : a 3 * b 0 + a 0 * b 3 - a 1 * b 2 - a 2 * b 1 = 0 := by
    linear_combination hdab - hda - hdb
  have huv : (a 2 * b 3 - a 3 * b 2) * (a 1 * b 3 - a 3 * b 1) = 0 := by
    linear_combination -(a 3 ^ 2) * hdb + (a 3 * b 3) * hP - (b 3 ^ 2) * hda
  rcases mul_eq_zero.mp huv with hu | hv
  · refine Or.inl ⟨(-a 3, a 2), by simp [ha3], ⟨by linear_combination -hda, by ring⟩,
      ⟨?_, by linear_combination hu⟩⟩
    have h1 : a 3 * (b 0 * -a 3 + b 1 * a 2) = 0 := by
      linear_combination a 1 * hu - a 3 * hP + b 3 * hda
    exact (mul_eq_zero.mp h1).resolve_left ha3
  · refine Or.inr ⟨(-a 3, a 1), by simp [ha3], ⟨by linear_combination -hda, by ring⟩,
      ⟨?_, by linear_combination hv⟩⟩
    have h1 : a 3 * (-a 3 * b 0 + a 1 * b 2) = 0 := by
      linear_combination a 2 * hv - a 3 * hP + b 3 * hda
    exact (mul_eq_zero.mp h1).resolve_left ha3
private theorem classify (hdt : ∀ a b : F, dt (a • α + b • β) = 0) :
    (∃ z : F × F, z ≠ 0 ∧ RD z α ∧ RD z β) ∨
    (∃ z : F × F, z ≠ 0 ∧ CD z α ∧ CD z β) := by
  have hα : dt α = 0 := by simpa using hdt 1 0
  have hβ : dt β = 0 := by simpa using hdt 0 1
  have hαβ : dt (α + β) = 0 := by simpa using hdt 1 1
  by_cases h3 : α 3 ≠ 0
  · exact classify_core h3 hα hβ hαβ
  by_cases h3' : β 3 ≠ 0
  · rcases classify_core h3' hβ hα (by rw [add_comm]; exact hαβ) with
      ⟨z, hz, h1, h2⟩ | ⟨z, hz, h1, h2⟩
    · exact Or.inl ⟨z, hz, h2, h1⟩
    · exact Or.inr ⟨z, hz, h2, h1⟩
  by_cases h3'' : (α + β) 3 ≠ 0
  · rcases classify_core h3'' hαβ hα (by
        have h := hdt 2 1
        convert h using 2
        funext i; simp; ring) with ⟨z, hz, h1, h2⟩ | ⟨z, hz, h1, h2⟩
    · simp only [RD, Pi.add_apply] at h1 h2
      exact Or.inl ⟨z, hz, h2, ⟨by linear_combination h1.1 - h2.1,
        by linear_combination h1.2 - h2.2⟩⟩
    · simp only [CD, Pi.add_apply] at h1 h2
      exact Or.inr ⟨z, hz, h2, ⟨by linear_combination h1.1 - h2.1,
        by linear_combination h1.2 - h2.2⟩⟩
  · simp only [Pi.add_apply, ne_eq, not_not] at h3 h3' h3''
    simp only [dt, h3, h3', mul_zero, zero_sub] at hα hβ
    have hpol : α 1 * β 2 + β 1 * α 2 = 0 := by
      have h := hαβ
      simp only [dt, Pi.add_apply, h3, h3', add_zero, mul_zero, zero_sub] at h
      linear_combination -h + hα + hβ
    have key : (α 1 = 0 ∧ β 1 = 0) ∨ (α 2 = 0 ∧ β 2 = 0) := by
      by_cases h1 : α 1 = 0
      · by_cases h2 : β 1 = 0
        · exact Or.inl ⟨h1, h2⟩
        · have hβ2 : β 2 = 0 := by
            have := (mul_eq_zero.mp (neg_eq_zero.mp hβ)).resolve_left h2; simpa using this
          have hα2 : α 2 = 0 := by
            rw [h1, hβ2] at hpol; simp at hpol
            exact hpol.resolve_left h2
          exact Or.inr ⟨hα2, hβ2⟩
      · have hα2 : α 2 = 0 := by
          have := (mul_eq_zero.mp (neg_eq_zero.mp hα)).resolve_left h1; simpa using this
        have hβ2 : β 2 = 0 := by
          rw [hα2] at hpol; simp at hpol
          exact hpol.resolve_left h1
        exact Or.inr ⟨hα2, hβ2⟩
    rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(0, 1), by simp, ⟨by simp [RD, h1], by simp [RD, h3]⟩,
        ⟨by simp [RD, h2], by simp [RD, h3']⟩⟩
    · exact Or.inr ⟨(0, 1), by simp, ⟨by simp [CD, h1], by simp [CD, h3]⟩,
        ⟨by simp [CD, h2], by simp [CD, h3']⟩⟩
private def ΦK (z : F × F) (E : Fin 4 → F) : F × F :=
  if z.1 ≠ 0 then (E 1 / z.1, E 3 / z.1) else (-E 0 / z.2, -E 2 / z.2)
private def ΦI (z : F × F) (E : Fin 4 → F) : F × F :=
  if z.1 ≠ 0 then (E 2 / z.1, E 3 / z.1) else (-E 0 / z.2, -E 1 / z.2)
private theorem ΦK_add (z : F × F) (E E' : Fin 4 → F) :
    ΦK z (E + E') = ΦK z E + ΦK z E' := by
  unfold ΦK; split_ifs <;> apply Prod.ext <;> simp [Pi.add_apply, add_div, neg_add] <;> ring
private theorem ΦK_smul (z : F × F) (s : F) (E : Fin 4 → F) :
    ΦK z (s • E) = s • ΦK z E := by
  unfold ΦK; split_ifs <;> apply Prod.ext <;> simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd] <;> ring
private theorem ΦI_add (z : F × F) (E E' : Fin 4 → F) :
    ΦI z (E + E') = ΦI z E + ΦI z E' := by
  unfold ΦI; split_ifs <;> apply Prod.ext <;> simp [Pi.add_apply, add_div, neg_add] <;> ring
private theorem ΦI_smul (z : F × F) (s : F) (E : Fin 4 → F) :
    ΦI z (s • E) = s • ΦI z E := by
  unfold ΦI; split_ifs <;> apply Prod.ext <;> simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd] <;> ring
private theorem eq_zero_of_ΦK {z : F × F} (hz : z ≠ 0) {E : Fin 4 → F}
    (hR : RD z E) (hΦ : ΦK z E = 0) : E = 0 := by
  unfold ΦK at hΦ; split_ifs at hΦ with hz1
  · simp only [Prod.mk_eq_zero, div_eq_zero_iff] at hΦ
    have h1 : E 1 = 0 := hΦ.1.resolve_right hz1
    have h3 : E 3 = 0 := hΦ.2.resolve_right hz1
    funext i; fin_cases i <;> simp only [Pi.zero_apply]
    · have := hR.1; rw [h1] at this; simp at this
      exact this.resolve_right hz1
    · exact h1
    · have := hR.2; rw [h3] at this; simp at this
      exact this.resolve_right hz1
    · exact h3
  · have hz2 : z.2 ≠ 0 := fun h => hz (Prod.ext (by simpa using hz1) (by simpa using h))
    simp only [Prod.mk_eq_zero, div_eq_zero_iff, neg_eq_zero] at hΦ
    have h0 : E 0 = 0 := hΦ.1.resolve_right hz2
    have h2 : E 2 = 0 := hΦ.2.resolve_right hz2
    funext i; fin_cases i <;> simp only [Pi.zero_apply]
    · exact h0
    · have := hR.1; rw [h0] at this; simp at this
      exact this.resolve_right hz2
    · exact h2
    · have := hR.2; rw [h2] at this; simp at this
      exact this.resolve_right hz2
private theorem eq_zero_of_ΦI {z : F × F} (hz : z ≠ 0) {E : Fin 4 → F}
    (hC : CD z E) (hΦ : ΦI z E = 0) : E = 0 := by
  unfold ΦI at hΦ; split_ifs at hΦ with hz1
  · simp only [Prod.mk_eq_zero, div_eq_zero_iff] at hΦ
    have h2 : E 2 = 0 := hΦ.1.resolve_right hz1
    have h3 : E 3 = 0 := hΦ.2.resolve_right hz1
    funext i; fin_cases i <;> simp only [Pi.zero_apply]
    · have := hC.1; rw [h2] at this; simp at this
      exact this.resolve_left hz1
    · have := hC.2; rw [h3] at this; simp at this
      exact this.resolve_left hz1
    · exact h2
    · exact h3
  · have hz2 : z.2 ≠ 0 := fun h => hz (Prod.ext (by simpa using hz1) (by simpa using h))
    simp only [Prod.mk_eq_zero, div_eq_zero_iff, neg_eq_zero] at hΦ
    have h0 : E 0 = 0 := hΦ.1.resolve_right hz2
    have h1 : E 1 = 0 := hΦ.2.resolve_right hz2
    funext i; fin_cases i <;> simp only [Pi.zero_apply]
    · exact h0
    · exact h1
    · have := hC.1; rw [h0] at this; simp at this
      exact this.resolve_left hz2
    · have := hC.2; rw [h1] at this; simp at this
      exact this.resolve_left hz2
private theorem gv_factorK {z : F × F} (hz : z ≠ 0) {E : Fin 4 → F} (hR : RD z E)
    (t1 t2 p p' : F) :
    gv t1 t2 E p p' = (z.1 * (1 + t1 * p) - z.2 * p) *
      (p' * (ΦK z E).1 + (1 + t2 * p') * (ΦK z E).2) := by
  unfold ΦK; split_ifs with hz1
  · apply mul_left_cancel₀ hz1
    field_simp
    unfold gv
    linear_combination (p * p') * hR.1 + (p * (1 + t2 * p')) * hR.2
  · have hz1' : z.1 = 0 := by simpa using hz1
    have hz2 : z.2 ≠ 0 := fun h => hz (Prod.ext (by simp [hz1']) (by simpa using h))
    have hE1 : E 1 = 0 := by
      have := hR.1; rw [hz1'] at this; simp at this
      exact this.resolve_right hz2
    have hE3 : E 3 = 0 := by
      have := hR.2; rw [hz1'] at this; simp at this
      exact this.resolve_right hz2
    field_simp
    unfold gv; rw [hz1', hE1, hE3]; ring
private theorem gv_factorI {z : F × F} (hz : z ≠ 0) {E : Fin 4 → F} (hC : CD z E)
    (t1 t2 p p' : F) :
    gv t1 t2 E p p' = (z.1 * (1 + t2 * p') - z.2 * p') *
      (p * (ΦI z E).1 + (1 + t1 * p) * (ΦI z E).2) := by
  unfold ΦI; split_ifs with hz1
  · apply mul_left_cancel₀ hz1
    field_simp
    unfold gv
    linear_combination (p * p') * hC.1 + (p' * (1 + t1 * p)) * hC.2
  · have hz1' : z.1 = 0 := by simpa using hz1
    have hz2 : z.2 ≠ 0 := fun h => hz (Prod.ext (by simp [hz1']) (by simpa using h))
    have hE2 : E 2 = 0 := by
      have := hC.1; rw [hz1'] at this; simp at this
      exact this.resolve_left hz2
    have hE3 : E 3 = 0 := by
      have := hC.2; rw [hz1'] at this; simp at this
      exact this.resolve_left hz2
    field_simp
    unfold gv; rw [hz1', hE2, hE3]; ring
private def tabA (x α β : Fin 4 → F) (k : Fin 4) : Fin 4 → F :=
  α + ((x 0 + x 1 + x 2 + x 3) - x k) • β
private theorem phi_data {Φ : (Fin 4 → F) → F × F}
    (hadd : ∀ E E', Φ (E + E') = Φ E + Φ E')
    (hsmul : ∀ (s : F) E, Φ (s • E) = s • Φ E)
    (h0 : ∀ a b : F, Φ (a • α + b • β) = 0 → a • α + b • β = 0)
    (hInd : ∀ a b : F, a • α + b • β = 0 → a = 0 ∧ b = 0)
    (hx : Function.Injective x) (θ' : F) :
    (∀ k, (Φ (tabA x α β k)).2 ≠ 0 ∨
      (Φ (tabA x α β k)).1 + θ' * (Φ (tabA x α β k)).2 ≠ 0) ∧
    (∀ k j, k ≠ j →
      (Φ (tabA x α β k)).1 + θ' * (Φ (tabA x α β k)).2 ≠ 0 ∨
      (Φ (tabA x α β j)).1 + θ' * (Φ (tabA x α β j)).2 ≠ 0) ∧
    (∀ k j, k ≠ j →
      (Φ (tabA x α β k)).1 + θ' * (Φ (tabA x α β k)).2 ≠ 0 →
      (Φ (tabA x α β j)).1 + θ' * (Φ (tabA x α β j)).2 ≠ 0 →
      -(Φ (tabA x α β k)).2 / ((Φ (tabA x α β k)).1 + θ' * (Φ (tabA x α β k)).2) ≠
      -(Φ (tabA x α β j)).2 / ((Φ (tabA x α β j)).1 + θ' * (Φ (tabA x α β j)).2)) := by
  have hΦne : ∀ k, Φ (tabA x α β k) ≠ 0 := by
    intro k hk
    have h1 : (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β = 0 :=
      h0 1 _ (by simpa [tabA] using hk)
    exact one_ne_zero (hInd 1 _ h1).1
  have prop : ∀ {k j : Fin 4} {s : F}, k ≠ j →
      Φ (tabA x α β k) = s • Φ (tabA x α β j) → False := by
    intro k j s hkj hs
    have e : (1 - s) • α +
        (((x 0 + x 1 + x 2 + x 3) - x k) - s * ((x 0 + x 1 + x 2 + x 3) - x j)) • β =
        tabA x α β k + (-s) • tabA x α β j := by
      funext i; simp [tabA, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hΦ0 : Φ ((1 - s) • α +
        (((x 0 + x 1 + x 2 + x 3) - x k) - s * ((x 0 + x 1 + x 2 + x 3) - x j)) • β) = 0 := by
      rw [e, hadd, hsmul, hs]; simp [neg_smul]
    obtain ⟨h1, h2⟩ := hInd _ _ (h0 _ _ hΦ0)
    have hs1 : s = 1 := by linear_combination -h1
    rw [hs1] at h2
    have : x k = x j := by linear_combination -h2
    exact hkj (hx this)
  refine ⟨fun k => ?_, fun k j hkj => ?_, fun k j hkj hk hj hroot => ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hΦne k
    refine Prod.ext ?_ hcon.1
    simp only [Prod.fst_zero]
    linear_combination hcon.2 - θ' * hcon.1
  · by_contra hcon
    push Not at hcon
    obtain ⟨hk, hj⟩ := hcon
    have hv2 : (Φ (tabA x α β j)).2 ≠ 0 := by
      intro h2
      apply hΦne j
      refine Prod.ext ?_ h2
      simp only [Prod.fst_zero]
      linear_combination hj - θ' * h2
    refine prop hkj (s := (Φ (tabA x α β k)).2 / (Φ (tabA x α β j)).2) ?_
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hv2]
      linear_combination (Φ (tabA x α β j)).2 * hk -
        (Φ (tabA x α β k)).2 * hj
    · simp only [Prod.smul_snd, smul_eq_mul]
      exact (div_mul_cancel₀ _ hv2).symm
  · have hdet : (Φ (tabA x α β k)).2 * (Φ (tabA x α β j)).1 =
        (Φ (tabA x α β j)).2 * (Φ (tabA x α β k)).1 := by
      have h := (div_eq_div_iff hk hj).mp hroot
      linear_combination -h
    by_cases hv2 : (Φ (tabA x α β j)).2 ≠ 0
    · refine prop hkj (s := (Φ (tabA x α β k)).2 / (Φ (tabA x α β j)).2) ?_
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hv2]
        linear_combination -hdet
      · simp only [Prod.smul_snd, smul_eq_mul]
        exact (div_mul_cancel₀ _ hv2).symm
    · have hv1 : (Φ (tabA x α β j)).1 ≠ 0 := by
        intro h1
        apply hΦne j
        exact Prod.ext h1 (by simpa using hv2)
      have hk2 : (Φ (tabA x α β k)).2 = 0 := by
        rw [show (Φ (tabA x α β j)).2 = 0 by simpa using hv2] at hdet
        simp at hdet
        exact hdet.resolve_right hv1
      refine prop hkj (s := (Φ (tabA x α β k)).1 / (Φ (tabA x α β j)).1) ?_
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, smul_eq_mul]
        exact (div_mul_cancel₀ _ hv1).symm
      · simp only [Prod.smul_snd, smul_eq_mul, hk2,
          show (Φ (tabA x α β j)).2 = 0 by simpa using hv2]
        simp
private def ev (P : F × F) (t : F) : F := P.1 + P.2 * t
private theorem families {h : F → F} {L : Fin 4 → F → F} {A B : F}
    {Ak Bk : Fin 4 → F} (hq : 4 ≤ Fintype.card F) (hx : Function.Injective x)
    (hh : ∀ p, h p = A + B * p) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hL : ∀ k p, L k p = Ak k + Bk k * p) (hL0 : ∀ k, Ak k ≠ 0 ∨ Bk k ≠ 0)
    (hmiss : ∀ k j, k ≠ j → Bk k ≠ 0 ∨ Bk j ≠ 0)
    (hdist : ∀ k j, k ≠ j → Bk k ≠ 0 → Bk j ≠ 0 → -Ak k / Bk k ≠ -Ak j / Bk j) :
    ∃ T : Finset ((F × F) × (F × F)),
      (∀ ℓ ∈ T, ∃ m n, m ≠ n ∧ h (ev ℓ.1 (x m)) * L n (ev ℓ.2 (x m)) = 0 ∧
        h (ev ℓ.1 (x n)) * L m (ev ℓ.2 (x n)) = 0) ∧
      (if B ≠ 0 then 10 * (Fintype.card F : ℤ) ^ 2 - 15 * Fintype.card F + 6
       else 3 * (Fintype.card F : ℤ) ^ 2) ≤ (#T : ℤ) := by
  classical
  set q := Fintype.card F with hqdef
  set r : Fin 4 → F := fun k => -Ak k / Bk k with hrdef
  have hLr : ∀ k, Bk k ≠ 0 → L k (r k) = 0 := by
    intro k hk; rw [hL k]; show Ak k + Bk k * (-Ak k / Bk k) = 0; field_simp; ring
  have hS : 3 ≤ #(univ.filter fun k : Fin 4 => Bk k ≠ 0) := by
    have hcompl : #(univ.filter fun k : Fin 4 => ¬ Bk k ≠ 0) ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      have ha0 : Bk a = 0 := by simpa using ha
      have hb0 : Bk b = 0 := by simpa using hb
      by_contra hab
      rcases hmiss a b hab with h | h <;> simp [ha0, hb0] at h
    have hsum := card_filter_add_card_filter_not (s := univ) (fun k : Fin 4 => Bk k ≠ 0)
    simp only [card_univ, Fintype.card_fin] at hsum; omega
  obtain ⟨T3, hT3sub, hT3card⟩ := exists_subset_card_eq hS
  obtain ⟨k1, k2, k3, h12, h13, h23, rfl⟩ := card_eq_three.mp hT3card
  have hkB : ∀ k ∈ ({k1, k2, k3} : Finset (Fin 4)), Bk k ≠ 0 := by
    intro k hk
    have := hT3sub hk
    simpa using this
  have hk1 : Bk k1 ≠ 0 := hkB k1 (by simp)
  have hk2 : Bk k2 ≠ 0 := hkB k2 (by simp)
  have hk3 : Bk k3 ≠ 0 := hkB k3 (by simp)
  by_cases hB : B ≠ 0
  · -- root c of h exists: three single-root families plus P ≡ c
    set c : F := -A / B with hcdef
    have hhc : h c = 0 := by rw [hh c]; show A + B * (-A / B) = 0; field_simp; ring
    set Pk : Fin 4 → Finset (F × F) := fun k =>
      (univ \ {0}).image fun s => (c - s * x k, s) with hPk
    set Qk : Fin 4 → Finset (F × F) := fun k =>
      (univ \ {k}).biUnion fun n => univ.image fun s => (r k - s * x n, s) with hQk
    have hPkcard : ∀ k, #(Pk k) = q - 1 := by
      intro k
      rw [hPk, card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2),
        card_sdiff]
      simp [hqdef]
    have hQkcard : ∀ k, #(Qk k) = 3 * q - 2 := by
      intro k
      have hcard3 : #(univ \ {k} : Finset (Fin 4)) = 3 := by
        rw [card_sdiff]; simp
      obtain ⟨n1, n2, n3, hn12, hn13, hn23, hnset⟩ := card_eq_three.mp hcard3
      have hAcard : ∀ n, #(univ.image fun s : F => (r k - s * x n, s)) = q := by
        intro n
        rw [card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2), card_univ]
      have hInter : ∀ n n' : Fin 4, n ≠ n' →
          (univ.image fun s : F => (r k - s * x n, s)) ∩
          (univ.image fun s : F => (r k - s * x n', s)) = {(r k, 0)} := by
        intro n n' hnn'
        ext Q
        simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨s, rfl⟩, ⟨s', hs'⟩⟩
          have hs : s' = s := (Prod.mk.inj hs').2
          have hfst : r k - s' * x n' = r k - s * x n := (Prod.mk.inj hs').1
          rw [hs] at hfst
          have hs0 : s = 0 := by
            have : s * (x n - x n') = 0 := by linear_combination hfst
            exact (mul_eq_zero.mp this).resolve_right
              (sub_ne_zero.mpr (fun h => hnn' (hx h)))
          simp [hs0]
        · rintro rfl
          exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
      have hunion : Qk k = (univ.image fun s : F => (r k - s * x n1, s)) ∪
          (univ.image fun s : F => (r k - s * x n2, s)) ∪
          (univ.image fun s : F => (r k - s * x n3, s)) := by
        simp only [hQk, hnset, biUnion_insert, singleton_biUnion, ← union_assoc]
      have hie := ie3 (univ.image fun s : F => (r k - s * x n1, s))
        (univ.image fun s : F => (r k - s * x n2, s))
        (univ.image fun s : F => (r k - s * x n3, s))
      rw [hInter n1 n2 hn12, hInter n1 n3 hn13, hInter n2 n3 hn23,
        hAcard n1, hAcard n2, hAcard n3] at hie
      have htriple : #({(r k, 0)} ∩
          (univ.image fun s : F => (r k - s * x n3, s))) = 1 := by
        simp [mem_image]
      rw [htriple] at hie
      simp only [card_singleton] at hie
      rw [hunion]; omega
    set F0 : Finset ((F × F) × (F × F)) := {(c, 0)} ×ˢ univ with hF0
    set Fk : Fin 4 → Finset ((F × F) × (F × F)) := fun k => Pk k ×ˢ Qk k with hFk
    have hF0card : #F0 = q ^ 2 := by simp [hF0, hqdef, sq]
    have hFkcard : ∀ k, #(Fk k) = (q - 1) * (3 * q - 2) := by
      intro k; rw [hFk, card_product, hPkcard k, hQkcard k]
    have hdisj0 : ∀ k, Disjoint F0 (Fk k) := by
      intro k
      rw [disjoint_left]
      rintro ℓ hℓ hℓ'
      simp only [hF0, mem_product, mem_singleton, mem_univ, and_true] at hℓ
      simp only [hFk, mem_product] at hℓ'
      obtain ⟨s, hs, hsℓ⟩ := mem_image.mp hℓ'.1
      simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hs
      have : ℓ.1.2 = s := by rw [← hsℓ]
      rw [hℓ] at this; simp at this
      exact hs this.symm
    have hdisjkk : ∀ k k' : Fin 4, k ≠ k' → Disjoint (Fk k) (Fk k') := by
      intro k k' hkk'
      rw [disjoint_left]
      rintro ℓ hℓ hℓ'
      simp only [hFk, mem_product] at hℓ hℓ'
      obtain ⟨s, hs, hsℓ⟩ := mem_image.mp hℓ.1
      obtain ⟨s', hs', hsℓ'⟩ := mem_image.mp hℓ'.1
      simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hs hs'
      have hss : s = s' := by
        have h1 : ℓ.1.2 = s := by rw [← hsℓ]
        have h2 : ℓ.1.2 = s' := by rw [← hsℓ']
        rw [h1] at h2; exact h2
      have hfst : c - s * x k = c - s * x k' := by
        have h1 : ℓ.1.1 = c - s * x k := by rw [← hsℓ]
        have h2 : ℓ.1.1 = c - s' * x k' := by rw [← hsℓ']
        rw [h1, ← hss] at h2; exact h2
      have : s * (x k' - x k) = 0 := by linear_combination hfst
      exact hs ((mul_eq_zero.mp this).resolve_right
        (sub_ne_zero.mpr (fun h => hkk' (hx h.symm))))
    have hevFk : ∀ k, Bk k ≠ 0 → ∀ ℓ ∈ Fk k, ∃ n, n ≠ k ∧
        h (ev ℓ.1 (x k)) * L n (ev ℓ.2 (x k)) = 0 ∧
        h (ev ℓ.1 (x n)) * L k (ev ℓ.2 (x n)) = 0 := by
      intro k hkB' ℓ hℓ
      simp only [hFk, mem_product] at hℓ
      obtain ⟨s, hs, hsℓ⟩ := mem_image.mp hℓ.1
      obtain ⟨n, hn, hnℓ⟩ := mem_biUnion.mp hℓ.2
      simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hn
      obtain ⟨s', -, hs'ℓ⟩ := mem_image.mp hnℓ
      refine ⟨n, hn, ?_, ?_⟩
      · have : ev ℓ.1 (x k) = c := by rw [← hsℓ]; simp [ev]
        rw [this, hhc]; simp
      · have : ev ℓ.2 (x n) = r k := by rw [← hs'ℓ]; simp [ev]
        rw [this, hLr k hkB']; simp
    refine ⟨F0 ∪ Fk k1 ∪ Fk k2 ∪ Fk k3, fun ℓ hℓ => ?_, ?_⟩
    · simp only [mem_union] at hℓ
      rcases hℓ with ((hℓ | hℓ) | hℓ) | hℓ
      · simp only [hF0, mem_product, mem_singleton, mem_univ, and_true] at hℓ
        refine ⟨k1, k2, h12, ?_, ?_⟩ <;> rw [hℓ] <;> simp [ev, hhc]
      · obtain ⟨n, hn, h1, h2⟩ := hevFk k1 hk1 ℓ hℓ
        exact ⟨k1, n, fun h => hn h.symm, h1, h2⟩
      · obtain ⟨n, hn, h1, h2⟩ := hevFk k2 hk2 ℓ hℓ
        exact ⟨k2, n, fun h => hn h.symm, h1, h2⟩
      · obtain ⟨n, hn, h1, h2⟩ := hevFk k3 hk3 ℓ hℓ
        exact ⟨k3, n, fun h => hn h.symm, h1, h2⟩
    · rw [if_pos hB, card_union_of_disjoint, card_union_of_disjoint,
        card_union_of_disjoint, hF0card, hFkcard k1, hFkcard k2, hFkcard k3]
      · have hq' : (4 : ℤ) ≤ q := by rw [hqdef]; exact_mod_cast hq
        push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ 3 * q)]
        nlinarith [sq_nonneg ((q : ℤ) - 4)]
      · exact hdisj0 k1
      · exact disjoint_union_left.mpr ⟨hdisj0 k2, hdisjkk k1 k2 h12⟩
      · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
          ⟨hdisj0 k3, hdisjkk k1 k3 h13⟩, hdisjkk k2 k3 h23⟩
  · -- B = 0: three pair families, Q determined, P free
    have hB0 : B = 0 := by simpa using hB
    set Qp : Fin 4 → Fin 4 → F × F := fun m n =>
      (r n - ((r m - r n) / (x n - x m)) * x m, (r m - r n) / (x n - x m)) with hQp
    have hevQp : ∀ {m n : Fin 4}, m ≠ n → ev (Qp m n) (x m) = r n ∧
        ev (Qp m n) (x n) = r m := by
      intro m n hmn
      have hne : x n - x m ≠ 0 := sub_ne_zero.mpr (fun h => hmn (hx h.symm))
      constructor <;> simp only [hQp, ev] <;> field_simp <;> ring
    set Fp : Fin 4 → Fin 4 → Finset ((F × F) × (F × F)) :=
      fun m n => univ ×ˢ {Qp m n} with hFp
    have hFpcard : ∀ m n, #(Fp m n) = q ^ 2 := by simp [hFp, hqdef, sq]
    have hevFp : ∀ {m n : Fin 4}, m ≠ n → Bk m ≠ 0 → Bk n ≠ 0 →
        ∀ ℓ ∈ Fp m n, ∃ a b, a ≠ b ∧
          h (ev ℓ.1 (x a)) * L b (ev ℓ.2 (x a)) = 0 ∧
          h (ev ℓ.1 (x b)) * L a (ev ℓ.2 (x b)) = 0 := by
      intro m n hmn hm hn ℓ hℓ
      simp only [hFp, mem_product, mem_univ, mem_singleton, true_and] at hℓ
      refine ⟨m, n, hmn, ?_, ?_⟩ <;> rw [hℓ]
      · rw [(hevQp hmn).1, hLr n hn]; simp
      · rw [(hevQp hmn).2, hLr m hm]; simp
    have hdisjFp : ∀ {m n m' n' : Fin 4} {k : Fin 4},
        ev (Qp m n) (x k) ≠ ev (Qp m' n') (x k) →
        Disjoint (Fp m n) (Fp m' n') := by
      intro m n m' n' k hk
      rw [disjoint_left]
      rintro ℓ hℓ hℓ'
      simp only [hFp, mem_product, mem_univ, mem_singleton, true_and] at hℓ hℓ'
      exact hk (by rw [← hℓ, ← hℓ'])
    refine ⟨Fp k1 k2 ∪ Fp k1 k3 ∪ Fp k2 k3, fun ℓ hℓ => ?_, ?_⟩
    · simp only [mem_union] at hℓ
      rcases hℓ with (hℓ | hℓ) | hℓ
      · exact hevFp h12 hk1 hk2 ℓ hℓ
      · exact hevFp h13 hk1 hk3 ℓ hℓ
      · exact hevFp h23 hk2 hk3 ℓ hℓ
    · rw [if_neg hB, card_union_of_disjoint, card_union_of_disjoint,
        hFpcard k1 k2, hFpcard k1 k3, hFpcard k2 k3]
      · push_cast; ring_nf; simp [sq]
      · exact hdisjFp (k := k1) (by
          rw [(hevQp h12).1, (hevQp h13).1]
          exact hdist k2 k3 h23 hk2 hk3)
      · exact disjoint_union_left.mpr ⟨hdisjFp (k := k2) (by
            rw [(hevQp h12).2, (hevQp h23).1]
            exact hdist k1 k3 h13 hk1 hk3),
          hdisjFp (k := k3) (by
            rw [(hevQp h13).2, (hevQp h23).2]
            exact hdist k1 k2 h12 hk1 hk2)⟩
private theorem compl_pair {m n : Fin 4} (hmn : m ≠ n) :
    ∃ i j, i ≠ j ∧ i ≠ m ∧ i ≠ n ∧ j ≠ m ∧ j ≠ n := by
  have hcard : #(univ \ {m, n} : Finset (Fin 4)) = 2 := by
    rw [card_sdiff]; simp [card_pair hmn]
  obtain ⟨i, j, hij, hset⟩ := card_eq_two.mp hcard
  have hi : i ∈ univ \ {m, n} := by rw [hset]; simp
  have hj : j ∈ univ \ {m, n} := by rw [hset]; simp
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hi hj
  exact ⟨i, j, hij, hi.1, hi.2, hj.1, hj.2⟩
private theorem mem_goodUnion_of_pair {θ : F × F} {ℓ : (F × F) × (F × F)}
    {i j m n : Fin 4} (hij : i ≠ j) (him : i ≠ m) (hin : i ≠ n)
    (hjm : j ≠ m) (hjn : j ≠ n) (hmn : m ≠ n)
    (h1 : pt ℓ (x m) ∈ Zs θ.1 θ.2 (tabA x α β n))
    (h2 : pt ℓ (x n) ∈ Zs θ.1 θ.2 (tabA x α β m)) :
    ℓ ∈ goodUnion x α β θ := by
  classical
  have hsum : x i + x j + x m + x n = x 0 + x 1 + x 2 + x 3 := by
    have hset : ({i, j, m, n} : Finset (Fin 4)) = univ := by
      apply eq_univ_of_card
      rw [card_insert_of_notMem (by simp [hij, him, hin]),
        card_insert_of_notMem (by simp [hjm, hjn]),
        card_pair hmn, Fintype.card_fin]
    have h := congrArg (∑ k ∈ ·, x k) hset
    simp only [sum_insert (by simp [hij, him, hin] : i ∉ ({j, m, n} : Finset (Fin 4))),
      sum_insert (by simp [hjm, hjn] : j ∉ ({m, n} : Finset (Fin 4))),
      sum_pair hmn] at h
    rw [Fin.sum_univ_four] at h
    linear_combination h
  have htab : ∀ {a b c d : Fin 4}, x a + x b + x c + x d = x 0 + x 1 + x 2 + x 3 →
      α + (x c + x a + x b) • β = tabA x α β d := by
    intro a b c d h
    unfold tabA
    congr 1
    congr 1
    linear_combination h
  refine mem_filter.mpr ⟨mem_univ _, i, j, m, n, hij, him, hin, hjm, hjn, hmn, ?_, ?_⟩
  · rwa [htab hsum]
  · rwa [htab (by linear_combination hsum : x i + x j + x n + x m =
      x 0 + x 1 + x 2 + x 3)]
theorem classA_good_ge (hx : Function.Injective x)
    (hInd : ∀ a b : F, a • α + b • β = 0 → a = 0 ∧ b = 0)
    (hq : 4 ≤ Fintype.card F)
    (hdt : ∀ a b : F, dt (a • α + b • β) = 0) :
    (Gq (Fintype.card F) : ℤ)
        + (4 * (Fintype.card F : ℤ) ^ 4 - 7 * (Fintype.card F : ℤ) ^ 2
            + 5 * (Fintype.card F : ℤ))
      ≤ ∑ θ : F × F, (#(goodUnion x α β θ) : ℤ) := by
  classical
  set q : ℤ := (Fintype.card F : ℤ) with hqdef
  have hq' : (4 : ℤ) ≤ q := by rw [hqdef]; exact_mod_cast hq
  have hfinal : ∀ S : Finset (F × F), (#S : ℤ) ≤ q →
      (∀ θ ∉ S, 10 * q ^ 2 - 15 * q + 6 ≤ (#(goodUnion x α β θ) : ℤ)) →
      (∀ θ ∈ S, 3 * q ^ 2 ≤ (#(goodUnion x α β θ) : ℤ)) →
      (Gq (Fintype.card F) : ℤ) + (4 * q ^ 4 - 7 * q ^ 2 + 5 * q) ≤
        ∑ θ : F × F, (#(goodUnion x α β θ) : ℤ) := by
    intro S hS h1 h2
    have h := sum_helper (fun θ => #(goodUnion x α β θ)) S q
      (10 * q ^ 2 - 15 * q + 6) (3 * q ^ 2) hS
      (by nlinarith [sq_nonneg (q - 4)]) h1 h2
    rw [Gq_cast hq]
    nlinarith [h, sq_nonneg (q - 4), mul_nonneg (show (0:ℤ) ≤ q - 4 by linarith)
      (show (0:ℤ) ≤ q - 4 by linarith)]
  rcases classify hdt with ⟨z, hz, hRα, hRβ⟩ | ⟨z, hz, hCα, hCβ⟩
  · -- Case K: common kernel
    have hRD : ∀ a b : F, RD z (a • α + b • β) := by
      intro a b
      constructor <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · linear_combination a * hRα.1 + b * hRβ.1
      · linear_combination a * hRα.2 + b * hRβ.2
    have h0 : ∀ a b : F, ΦK z (a • α + b • β) = 0 → a • α + b • β = 0 :=
      fun a b h => eq_zero_of_ΦK hz (hRD a b) h
    have hper : ∀ θ : F × F,
        (if z.1 * θ.1 - z.2 ≠ 0 then 10 * q ^ 2 - 15 * q + 6 else 3 * q ^ 2) ≤
          (#(goodUnion x α β θ) : ℤ) := by
      intro θ
      obtain ⟨hL0, hmiss, hdist⟩ := phi_data (ΦK_add z) (ΦK_smul z) h0 hInd hx θ.2
      obtain ⟨T, hTev, hTcard⟩ := families (h := fun p => z.1 + (z.1 * θ.1 - z.2) * p)
        (L := fun k p' => (ΦK z (tabA x α β k)).2 +
          ((ΦK z (tabA x α β k)).1 + θ.2 * (ΦK z (tabA x α β k)).2) * p')
        (A := z.1) (B := z.1 * θ.1 - z.2)
        (Ak := fun k => (ΦK z (tabA x α β k)).2)
        (Bk := fun k => (ΦK z (tabA x α β k)).1 + θ.2 * (ΦK z (tabA x α β k)).2)
        hq hx (fun p => rfl) (by
          by_contra hcon; push Not at hcon
          exact hz (Prod.ext_iff.mpr ⟨hcon.1, by
            simp only [Prod.snd_zero]
            linear_combination -hcon.2 + θ.1 * hcon.1⟩))
        (fun k p' => rfl) hL0 hmiss hdist
      refine hTcard.trans ?_
      have hsub : T ⊆ goodUnion x α β θ := by
        intro ℓ hℓ
        obtain ⟨m, n, hmn, hev1, hev2⟩ := hTev ℓ hℓ
        obtain ⟨i, j, hij, him, hin, hjm, hjn⟩ := compl_pair hmn
        refine mem_goodUnion_of_pair hij him hin hjm hjn hmn ?_ ?_
        · rw [mem_Zs, show pt ℓ (x m) = (ev ℓ.1 (x m), ev ℓ.2 (x m)) from rfl,
            gv_factorK hz (by simpa [tabA] using hRD 1 ((x 0 + x 1 + x 2 + x 3) - x n)) θ.1 θ.2 (ev ℓ.1 (x m)) (ev ℓ.2 (x m))]
          have e1 : z.1 * (1 + θ.1 * ev ℓ.1 (x m)) - z.2 * ev ℓ.1 (x m) =
              z.1 + (z.1 * θ.1 - z.2) * ev ℓ.1 (x m) := by ring
          have e2 : ev ℓ.2 (x m) * (ΦK z (tabA x α β n)).1 +
              (1 + θ.2 * ev ℓ.2 (x m)) * (ΦK z (tabA x α β n)).2 =
              (ΦK z (tabA x α β n)).2 + ((ΦK z (tabA x α β n)).1 +
                θ.2 * (ΦK z (tabA x α β n)).2) * ev ℓ.2 (x m) := by ring
          rw [e1, e2]; exact hev1
        · rw [mem_Zs, show pt ℓ (x n) = (ev ℓ.1 (x n), ev ℓ.2 (x n)) from rfl,
            gv_factorK hz (by simpa [tabA] using hRD 1 ((x 0 + x 1 + x 2 + x 3) - x m)) θ.1 θ.2 (ev ℓ.1 (x n)) (ev ℓ.2 (x n))]
          have e1 : z.1 * (1 + θ.1 * ev ℓ.1 (x n)) - z.2 * ev ℓ.1 (x n) =
              z.1 + (z.1 * θ.1 - z.2) * ev ℓ.1 (x n) := by ring
          have e2 : ev ℓ.2 (x n) * (ΦK z (tabA x α β m)).1 +
              (1 + θ.2 * ev ℓ.2 (x n)) * (ΦK z (tabA x α β m)).2 =
              (ΦK z (tabA x α β m)).2 + ((ΦK z (tabA x α β m)).1 +
                θ.2 * (ΦK z (tabA x α β m)).2) * ev ℓ.2 (x n) := by ring
          rw [e1, e2]; exact hev2

      exact_mod_cast card_le_card hsub
    refine hfinal (univ.filter fun θ : F × F => z.1 * θ.1 - z.2 = 0) ?_ ?_ ?_
    · by_cases hz1 : z.1 = 0
      · have hz2 : z.2 ≠ 0 := fun h => hz (Prod.ext (by simp [hz1]) (by simpa using h))
        have : (univ.filter fun θ : F × F => z.1 * θ.1 - z.2 = 0) = ∅ := by
          rw [filter_eq_empty_iff]
          intro θ _ hθ
          rw [hz1] at hθ; simp at hθ
          exact hz2 hθ
        rw [this]; simp; linarith
      · have hsub : (univ.filter fun θ : F × F => z.1 * θ.1 - z.2 = 0) ⊆
            {z.2 / z.1} ×ˢ univ := by
          intro θ hθ
          simp only [mem_filter, mem_univ, true_and] at hθ
          simp only [mem_product, mem_singleton, mem_univ, and_true]
          rw [eq_div_iff hz1]
          linear_combination hθ
        have hle := card_le_card hsub
        simp only [card_product, card_singleton, card_univ, one_mul] at hle
        rw [hqdef]; exact_mod_cast hle
    · intro θ hθ
      simp only [mem_filter, mem_univ, true_and, not_not] at hθ
      have := hper θ
      rwa [if_pos hθ] at this
    · intro θ hθ
      simp only [mem_filter, mem_univ, true_and] at hθ
      have := hper θ
      rwa [if_neg (by simp [hθ])] at this
  · -- Case I: common image
    have hCD : ∀ a b : F, CD z (a • α + b • β) := by
      intro a b
      constructor <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · linear_combination a * hCα.1 + b * hCβ.1
      · linear_combination a * hCα.2 + b * hCβ.2
    have h0 : ∀ a b : F, ΦI z (a • α + b • β) = 0 → a • α + b • β = 0 :=
      fun a b h => eq_zero_of_ΦI hz (hCD a b) h
    have hper : ∀ θ : F × F,
        (if z.1 * θ.2 - z.2 ≠ 0 then 10 * q ^ 2 - 15 * q + 6 else 3 * q ^ 2) ≤
          (#(goodUnion x α β θ) : ℤ) := by
      intro θ
      obtain ⟨hL0, hmiss, hdist⟩ := phi_data (ΦI_add z) (ΦI_smul z) h0 hInd hx θ.1
      obtain ⟨T, hTev, hTcard⟩ := families (h := fun p => z.1 + (z.1 * θ.2 - z.2) * p)
        (L := fun k p => (ΦI z (tabA x α β k)).2 +
          ((ΦI z (tabA x α β k)).1 + θ.1 * (ΦI z (tabA x α β k)).2) * p)
        (A := z.1) (B := z.1 * θ.2 - z.2)
        (Ak := fun k => (ΦI z (tabA x α β k)).2)
        (Bk := fun k => (ΦI z (tabA x α β k)).1 + θ.1 * (ΦI z (tabA x α β k)).2)
        hq hx (fun p => rfl) (by
          by_contra hcon; push Not at hcon
          exact hz (Prod.ext_iff.mpr ⟨hcon.1, by
            simp only [Prod.snd_zero]
            linear_combination -hcon.2 + θ.2 * hcon.1⟩))
        (fun k p => rfl) hL0 hmiss hdist
      have hcardT : #T = #(T.image Prod.swap) :=
        (card_image_of_injective T (fun a b h =>
          Prod.ext_iff.mpr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩)).symm
      refine hTcard.trans ?_
      have hsub : T.image Prod.swap ⊆ goodUnion x α β θ := by
        intro ℓ' hℓ'
        obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hℓ'
        obtain ⟨m, n, hmn, hev1, hev2⟩ := hTev ℓ hℓ
        obtain ⟨i, j, hij, him, hin, hjm, hjn⟩ := compl_pair hmn
        refine mem_goodUnion_of_pair hij him hin hjm hjn hmn ?_ ?_
        · rw [mem_Zs, show pt (Prod.swap ℓ) (x m) = (ev ℓ.2 (x m), ev ℓ.1 (x m)) from rfl,
            gv_factorI hz (by simpa [tabA] using hCD 1 ((x 0 + x 1 + x 2 + x 3) - x n)) θ.1 θ.2 (ev ℓ.2 (x m)) (ev ℓ.1 (x m))]
          have e1 : z.1 * (1 + θ.2 * ev ℓ.1 (x m)) - z.2 * ev ℓ.1 (x m) =
              z.1 + (z.1 * θ.2 - z.2) * ev ℓ.1 (x m) := by ring
          have e2 : ev ℓ.2 (x m) * (ΦI z (tabA x α β n)).1 +
              (1 + θ.1 * ev ℓ.2 (x m)) * (ΦI z (tabA x α β n)).2 =
              (ΦI z (tabA x α β n)).2 + ((ΦI z (tabA x α β n)).1 +
                θ.1 * (ΦI z (tabA x α β n)).2) * ev ℓ.2 (x m) := by ring
          rw [e1, e2]; exact hev1
        · rw [mem_Zs, show pt (Prod.swap ℓ) (x n) = (ev ℓ.2 (x n), ev ℓ.1 (x n)) from rfl,
            gv_factorI hz (by simpa [tabA] using hCD 1 ((x 0 + x 1 + x 2 + x 3) - x m)) θ.1 θ.2 (ev ℓ.2 (x n)) (ev ℓ.1 (x n))]
          have e1 : z.1 * (1 + θ.2 * ev ℓ.1 (x n)) - z.2 * ev ℓ.1 (x n) =
              z.1 + (z.1 * θ.2 - z.2) * ev ℓ.1 (x n) := by ring
          have e2 : ev ℓ.2 (x n) * (ΦI z (tabA x α β m)).1 +
              (1 + θ.1 * ev ℓ.2 (x n)) * (ΦI z (tabA x α β m)).2 =
              (ΦI z (tabA x α β m)).2 + ((ΦI z (tabA x α β m)).1 +
                θ.1 * (ΦI z (tabA x α β m)).2) * ev ℓ.2 (x n) := by ring
          rw [e1, e2]; exact hev2

      rw [hcardT]; exact_mod_cast card_le_card hsub
    refine hfinal (univ.filter fun θ : F × F => z.1 * θ.2 - z.2 = 0) ?_ ?_ ?_
    · by_cases hz1 : z.1 = 0
      · have hz2 : z.2 ≠ 0 := fun h => hz (Prod.ext (by simp [hz1]) (by simpa using h))
        have : (univ.filter fun θ : F × F => z.1 * θ.2 - z.2 = 0) = ∅ := by
          rw [filter_eq_empty_iff]
          intro θ _ hθ
          rw [hz1] at hθ; simp at hθ
          exact hz2 hθ
        rw [this]; simp; linarith
      · have hsub : (univ.filter fun θ : F × F => z.1 * θ.2 - z.2 = 0) ⊆
            univ ×ˢ {z.2 / z.1} := by
          intro θ hθ
          simp only [mem_filter, mem_univ, true_and] at hθ
          simp only [mem_product, mem_singleton, mem_univ, true_and]
          rw [eq_div_iff hz1]
          linear_combination hθ
        have hle := card_le_card hsub
        simp only [card_product, card_singleton, card_univ, mul_one] at hle
        rw [hqdef]; exact_mod_cast hle
    · intro θ hθ
      simp only [mem_filter, mem_univ, true_and, not_not] at hθ
      have := hper θ
      rwa [if_pos hθ] at this
    · intro θ hθ
      simp only [mem_filter, mem_univ, true_and] at hθ
      have := hper θ
      rwa [if_neg (by simp [hθ])] at this
