import ArkLib.Data.CodingTheory.ProximityGap.Errors
open Finset
namespace AffineK3

section Generic
variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
lemma card_eq_sum_ite (S : Finset α) (p : α → Prop) [DecidablePred p] :
    #(S.filter p) = ∑ ℓ ∈ S, if p ℓ then 1 else 0 := by
  simp [Finset.sum_boole]

omit [DecidableEq α] in
lemma sum_ite_eq_card (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ ℓ ∈ S, if p ℓ then 1 else 0) = #(S.filter p) := by
  simp [Finset.sum_boole]


end Generic

lemma arith (K t n1 q : ℕ) (hK : 1 ≤ K) (hn : n1 + 2 * t = 3 * K + 2)
    (hq : 3 * K + 4 ≤ 2 * q) (hsp : ¬ (K = 1 ∧ t = 2)) :
    n1 * t + 3 * t * q + 2 * n1 * ((3 * K + 1) / 2) ≤ 6 * K * q + 5
    ∨ n1 * (n1 - 1) + 6 * t * q ≤ 6 * K * q + 5 := by
  by_cases hK4 : K ≤ 4
  · have ht : t ≤ 7 := by omega
    interval_cases K <;> interval_cases t <;> omega
  · have hK5 : 5 ≤ K := by omega
    rcases Nat.even_or_odd K with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hH : (3 * K + 1) / 2 = 3 * u := by omega
      have hqmin : 3 * u + 2 ≤ q := by omega
      by_cases hcase : 2 * t ≤ 3 * u - 1
      · right
        have htK : t < K := by omega
        have hn1 : 1 ≤ n1 := by omega
        have key : (n1 : ℤ) * ((n1 : ℤ) - 1) + 6 * t * q ≤ 6 * K * q + 5 := by
          nlinarith only [hn, hqmin, hcase, hu, hK5,
            mul_nonneg (show (0 : ℤ) ≤ (t : ℤ) + 1 by omega)
              (show (0 : ℤ) ≤ 3 * (u : ℤ) - 1 - 2 * t by omega),
            mul_nonneg (show (0 : ℤ) ≤ (q : ℤ) - (3 * u + 2) by omega)
              (show (0 : ℤ) ≤ (K : ℤ) - t by omega)]
        have key2 : ((n1 * (n1 - 1) + 6 * t * q : ℕ) : ℤ)
            ≤ ((6 * K * q + 5 : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hn1]
          linarith only [key]
        exact_mod_cast key2
      · left
        rw [hH]
        have ht2K : t < 2 * K := by omega
        have key : (n1 : ℤ) * t + 3 * t * q + 2 * n1 * (3 * u) ≤ 6 * K * q + 5 := by
          nlinarith only [hn, hqmin, hcase, hu, hK5,
            mul_nonneg (show (0 : ℤ) ≤ (t : ℤ) - 4 by omega)
              (show (0 : ℤ) ≤ 2 * (t : ℤ) - 3 * u by omega),
            mul_nonneg (show (0 : ℤ) ≤ (q : ℤ) - (3 * u + 2) by omega)
              (show (0 : ℤ) ≤ 2 * (K : ℤ) - t by omega)]
        exact_mod_cast key
    · have hH : (3 * K + 1) / 2 = 3 * u + 2 := by omega
      have hqmin : 3 * u + 4 ≤ q := by omega
      by_cases hcase : 2 * t ≤ 3 * u + 1
      · right
        have htK : t < K := by omega
        have hn1 : 1 ≤ n1 := by omega
        have key : (n1 : ℤ) * ((n1 : ℤ) - 1) + 6 * t * q ≤ 6 * K * q + 5 := by
          nlinarith only [hn, hqmin, hcase, hu, hK5,
            mul_nonneg (show (0 : ℤ) ≤ (t : ℤ) + 2 by omega)
              (show (0 : ℤ) ≤ 3 * (u : ℤ) + 1 - 2 * t by omega),
            mul_nonneg (show (0 : ℤ) ≤ (q : ℤ) - (3 * u + 4) by omega)
              (show (0 : ℤ) ≤ (K : ℤ) - t by omega)]
        have key2 : ((n1 * (n1 - 1) + 6 * t * q : ℕ) : ℤ)
            ≤ ((6 * K * q + 5 : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hn1]
          linarith only [key]
        exact_mod_cast key2
      · left
        rw [hH]
        have ht2K : t < 2 * K := by omega
        have key : (n1 : ℤ) * t + 3 * t * q + 2 * n1 * (3 * u + 2)
            ≤ 6 * K * q + 5 := by
          nlinarith only [hn, hqmin, hcase, hu, hK5,
            mul_nonneg (show (0 : ℤ) ≤ (t : ℤ) - 4 by omega)
              (show (0 : ℤ) ≤ 2 * (t : ℤ) - 3 * u - 1 by omega),
            mul_nonneg (show (0 : ℤ) ≤ (q : ℤ) - (3 * u + 4) by omega)
              (show (0 : ℤ) ≤ 2 * (K : ℤ) - t by omega)]
        exact_mod_cast key

lemma final_sigma1 (N K q : ℕ) (h6 : 6 * N ≤ (K * 3 + 1) * (K * 3))
    (hKq : 3 * K * (3 * K + 3) ≤ 6 * (K * q)) : N ≤ K * q := by
  ring_nf at h6 hKq ⊢
  omega

lemma final_special (N Sab Saa tt n1 K q : ℕ) (hsum : 2 * N ≤ 2 * Sab + Saa)
    (hSab : Sab ≤ tt * n1) (hSaa : Saa ≤ tt * (tt - 1))
    (htt : tt = 2) (hn1 : n1 = 1) (hK : K = 1) (hq : 4 ≤ q) : N ≤ K * q := by
  subst htt
  subst hn1
  subst hK
  omega

lemma final_b1 (N Sab Sa Sb n1 tt K q Hf : ℕ)
    (hsum : 6 * N ≤ Sab + 3 * Sa + 2 * Sb) (hSab : Sab ≤ n1 * tt)
    (hSa : Sa ≤ tt * q) (hSb : Sb ≤ n1 * Hf)
    (h1 : n1 * tt + 3 * (tt * q) + 2 * (n1 * Hf) ≤ 6 * (K * q) + 5) :
    N ≤ K * q := by
  omega

lemma final_b2 (N Sbb Sa n1 tt K q : ℕ)
    (hsum : 6 * N ≤ Sbb + 6 * Sa) (hSbb : Sbb ≤ n1 * (n1 - 1))
    (hSa : Sa ≤ tt * q)
    (h2 : n1 * (n1 - 1) + 6 * (tt * q) ≤ 6 * (K * q) + 5) :
    N ≤ K * q := by
  omega

open B_3970
section Plane
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in
lemma uniq (H : Finset (F × F)) {ℓ ℓ' : Option F × F} (h : ℓ ≠ ℓ') :
    #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2 ∧ OddLoss.pr ℓ'.1 p = ℓ'.2) ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp p' hp'
  simp only [Finset.mem_filter] at hp hp'
  obtain ⟨-, hpa, hpb⟩ := hp
  obtain ⟨-, hp'a, hp'b⟩ := hp'
  by_contra hne
  have hsub_a : OddLoss.pr ℓ.1 (p - p') = 0 := by
    have hh := OddLoss.pr_sub ℓ.1 p p'
    rw [hpa, hp'a] at hh
    simpa using hh.symm
  have hsub_b : OddLoss.pr ℓ'.1 (p - p') = 0 := by
    have hh := OddLoss.pr_sub ℓ'.1 p p'
    rw [hpb, hp'b] at hh
    simpa using hh.symm
  have hdir_a : ℓ.1 = OddLoss.dirOf (p - p') :=
    (OddLoss.pr_eq_zero_iff (sub_ne_zero.mpr hne) ℓ.1).mp hsub_a
  have hdir_b : ℓ'.1 = OddLoss.dirOf (p - p') :=
    (OddLoss.pr_eq_zero_iff (sub_ne_zero.mpr hne) ℓ'.1).mp hsub_b
  have h1 : ℓ.1 = ℓ'.1 := by rw [hdir_a, hdir_b]
  have h2 : ℓ.2 = ℓ'.2 := by rw [← hpa, h1, hpb]
  exact h (Prod.ext h1 h2)

omit [Fintype F] in
lemma incid_eq (H : Finset (F × F)) (S : Finset (Option F × F)) :
    (∑ p ∈ H, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
    = ∑ ℓ ∈ S, #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2) := by
  simp only [card_eq_sum_ite]
  exact Finset.sum_comm

omit [Fintype F] in
lemma incid_le (H : Finset (F × F)) (S : Finset (Option F × F)) (q : ℕ)
    (h : ∀ ℓ ∈ S, #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2) ≤ q) :
    (∑ p ∈ H, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)) ≤ #S * q := by
  rw [incid_eq]
  calc (∑ ℓ ∈ S, #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2)) ≤ ∑ _ℓ ∈ S, q :=
        Finset.sum_le_sum h
    _ = #S * q := by rw [Finset.sum_const, smul_eq_mul]

omit [Fintype F] in
lemma pair_le (H : Finset (F × F)) (S T : Finset (Option F × F))
    (huniq : ∀ s ∈ S, ∀ t ∈ T, #(H.filter fun p => OddLoss.pr s.1 p = s.2 ∧ OddLoss.pr t.1 p = t.2) ≤ 1) :
    (∑ p ∈ H, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) * #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
    ≤ #S * #T := by
  have hexp : ∀ p : F × F, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) * #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
      = ∑ s ∈ S, ∑ t ∈ T, if OddLoss.pr s.1 p = s.2 ∧ OddLoss.pr t.1 p = t.2 then 1 else 0 := by
    intro p
    rw [card_eq_sum_ite, card_eq_sum_ite, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hs : OddLoss.pr s.1 p = s.2 <;> by_cases ht : OddLoss.pr t.1 p = t.2 <;> simp [hs, ht]
  calc (∑ p ∈ H, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) * #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
      = ∑ s ∈ S, ∑ t ∈ T, #(H.filter fun p => OddLoss.pr s.1 p = s.2 ∧ OddLoss.pr t.1 p = t.2) := by
        rw [Finset.sum_congr rfl fun p _ => hexp p, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => sum_ite_eq_card _ _
    _ ≤ ∑ s ∈ S, ∑ _t ∈ T, 1 :=
        Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => huniq s hs t ht
    _ = #S * #T := by simp [Finset.sum_const, smul_eq_mul]

omit [Fintype F] in
lemma ordered_pair_le (H : Finset (F × F)) (S : Finset (Option F × F))
    (huniq : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → #(H.filter fun p => OddLoss.pr s.1 p = s.2 ∧ OddLoss.pr t.1 p = t.2) ≤ 1) :
    (∑ p ∈ H, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) * (#(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1))
    ≤ #S * (#S - 1) := by
  have hexp : ∀ p : F × F,
      #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) * (#(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1)
      = ∑ s ∈ S, ∑ t ∈ S, if s ≠ t ∧ OddLoss.pr s.1 p = s.2 ∧ OddLoss.pr t.1 p = t.2 then 1 else 0 := by
    intro p
    have hinner : ∀ s ∈ S,
        (∑ t ∈ S, if s ≠ t ∧ OddLoss.pr s.1 p = s.2 ∧ OddLoss.pr t.1 p = t.2 then 1 else 0)
        = if OddLoss.pr s.1 p = s.2 then #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1 else 0 := by
      intro s hsS
      by_cases hs : OddLoss.pr s.1 p = s.2
      · rw [ite_eq_left hs, sum_ite_eq_card]
        have hfilter : (S.filter fun t => s ≠ t ∧ OddLoss.pr s.1 p = s.2 ∧ OddLoss.pr t.1 p = t.2)
            = (S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2).erase s := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨htS, hst, -, ht⟩
            exact ⟨fun h => hst h.symm, htS, ht⟩
          · rintro ⟨hts, htS, ht⟩
            exact ⟨htS, fun h => hts h.symm, hs, ht⟩
        rw [hfilter, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hsS, hs⟩)]
      · rw [ite_eq_right hs]
        exact Finset.sum_eq_zero fun t _ => by simp [hs]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul]
  calc (∑ p ∈ H, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) * (#(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1))
      = ∑ s ∈ S, ∑ t ∈ S, ∑ p ∈ H, if s ≠ t ∧ OddLoss.pr s.1 p = s.2 ∧ OddLoss.pr t.1 p = t.2 then 1 else 0 := by
        rw [Finset.sum_congr rfl fun p _ => hexp p, Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, if s ≠ t then 1 else 0 := by
        refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
        by_cases hst : s = t
        · subst hst
          simp
        · rw [ite_eq_left hst, sum_ite_eq_card]
          refine le_trans (Finset.card_le_card ?_) (huniq s hs t ht hst)
          intro p hp
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, hp.2.2⟩
    _ = #S * (#S - 1) := by
        have hinner : ∀ s ∈ S, (∑ t ∈ S, if s ≠ t then 1 else 0) = #S - 1 := by
          intro s hsS
          rw [sum_ite_eq_card]
          have hfilter : (S.filter fun t => s ≠ t) = S.erase s := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨htS, hst⟩
              exact ⟨fun h => hst h.symm, htS⟩
            · rintro ⟨hts, htS⟩
              exact ⟨htS, fun h => hts h.symm⟩
          rw [hfilter, Finset.card_erase_of_mem hsS]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

omit [Fintype F] in
lemma hbudget (H : Finset (F × F)) (L : Finset (Option F × F)) (x : Option F × F → ℕ) (mu : F × F → ℕ)
    (hmu : ∀ p, mu p = ∑ ℓ ∈ L, if OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0)
    (huniq : ∀ s ∈ L, ∀ t ∈ L, s ≠ t → #(H.filter fun p => OddLoss.pr s.1 p = s.2 ∧ OddLoss.pr t.1 p = t.2) ≤ 1)
    {ℓ0 : Option F × F} (hℓ0 : ℓ0 ∈ L) :
    (∑ p ∈ H, if OddLoss.pr ℓ0.1 p = ℓ0.2 then mu p - x ℓ0 else 0)
    ≤ (∑ ℓ ∈ L, x ℓ) - x ℓ0 := by
  have hexp : ∀ p : F × F, (if OddLoss.pr ℓ0.1 p = ℓ0.2 then mu p - x ℓ0 else 0)
      = ∑ ℓ ∈ L.erase ℓ0, if OddLoss.pr ℓ0.1 p = ℓ0.2 ∧ OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0 := by
    intro p
    by_cases h0 : OddLoss.pr ℓ0.1 p = ℓ0.2
    · rw [ite_eq_left h0]
      have hsplit : mu p = x ℓ0 + ∑ ℓ ∈ L.erase ℓ0, if OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0 := by
        rw [hmu p, ← Finset.add_sum_erase L (fun ℓ => if OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0) hℓ0,
          ite_eq_left h0]
      rw [hsplit, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases hℓ : OddLoss.pr ℓ.1 p = ℓ.2 <;> simp [h0, hℓ]
    · rw [ite_eq_right h0]
      exact (Finset.sum_eq_zero fun ℓ _ =>
        ite_eq_right (fun h => h0 h.1)).symm
  calc (∑ p ∈ H, if OddLoss.pr ℓ0.1 p = ℓ0.2 then mu p - x ℓ0 else 0)
      = ∑ ℓ ∈ L.erase ℓ0, ∑ p ∈ H, if OddLoss.pr ℓ0.1 p = ℓ0.2 ∧ OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0 := by
        rw [Finset.sum_congr rfl fun p _ => hexp p]
        exact Finset.sum_comm
    _ ≤ ∑ ℓ ∈ L.erase ℓ0, x ℓ := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓL : ℓ ∈ L := Finset.mem_of_mem_erase hℓ
        have hne : ℓ0 ≠ ℓ := by
          intro h
          subst h
          exact Finset.notMem_erase ℓ0 L hℓ
        calc (∑ p ∈ H, if OddLoss.pr ℓ0.1 p = ℓ0.2 ∧ OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0)
            = #(H.filter fun p => OddLoss.pr ℓ0.1 p = ℓ0.2 ∧ OddLoss.pr ℓ.1 p = ℓ.2) * x ℓ := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          _ ≤ 1 * x ℓ := Nat.mul_le_mul_right _ (huniq ℓ0 hℓ0 ℓ hℓL hne)
          _ = x ℓ := one_mul _
    _ ≤ (∑ ℓ ∈ L, x ℓ) - x ℓ0 := by
        have h := Finset.add_sum_erase L x hℓ0
        omega


theorem plane_aux : ∀ m : ℕ, ∀ {I : Type} [Fintype I] (D : I → Option F) (Cv : I → F)
    {K σ : ℕ}, σ < 3 → Fintype.card I = m → m = K * 3 + σ
    → m + 2 ≤ 2 * Fintype.card F
    → #(univ.filter fun p => 3 ≤ OddLoss.mu D Cv p) ≤ K * Fintype.card F := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro I _ D Cv K σ hσ hcard hm hmq
    by_cases hK0 : K = 0
    · subst hK0
      simp only [zero_mul, zero_add] at hm
      have hmu_le : ∀ p : F × F, OddLoss.mu D Cv p ≤ m := by
        intro p
        unfold OddLoss.mu
        calc #(univ.filter fun i => OddLoss.pr (D i) p = Cv i) ≤ #univ :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = m := by rw [Finset.card_univ, hcard]
      have hempty : (univ.filter fun p => 3 ≤ OddLoss.mu D Cv p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _
        have h1 := hmu_le p
        omega
      rw [hempty]
      simp
    · have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
      set L : Finset (Option F × F) := univ.image fun i => (D i, Cv i) with hLdef
      set x : Option F × F → ℕ := fun ℓ => OddLoss.ml D Cv ℓ.1 ℓ.2 with hxdef
      have hx_eq : ∀ ℓ : Option F × F,
          x ℓ = #(univ.filter fun i => (D i, Cv i) = ℓ) := by
        intro ℓ
        rw [hxdef]
        unfold OddLoss.ml
        congr 1
      have hx1 : ∀ ℓ ∈ L, 1 ≤ x ℓ := by
        intro ℓ hℓ
        rw [hLdef] at hℓ
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hℓ
        rw [hx_eq]
        exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
      have hsumx : ∑ ℓ ∈ L, x ℓ = m := by
        have h := Finset.card_eq_sum_card_image (fun i => (D i, Cv i)) (univ : Finset I)
        rw [Finset.card_univ, hcard, ← hLdef] at h
        rw [h]
        exact Finset.sum_congr rfl fun ℓ _ => hx_eq ℓ
      have hmu : ∀ p : F × F, OddLoss.mu D Cv p
          = ∑ ℓ ∈ L, if OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0 := by
        intro p
        unfold OddLoss.mu
        have h := Finset.card_eq_sum_card_fiberwise
          (s := univ.filter fun i => OddLoss.pr (D i) p = Cv i) (t := L)
          (f := fun i => (D i, Cv i))
          (by intro i _
              rw [hLdef]
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        rw [h]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        by_cases hℓp : OddLoss.pr ℓ.1 p = ℓ.2
        · rw [ite_eq_left hℓp, hx_eq]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨-, hi⟩
            exact hi
          · intro hi
            refine ⟨?_, hi⟩
            have h1 := congrArg Prod.fst hi
            have h2 := congrArg Prod.snd hi
            simp only [] at h1 h2
            rw [h1, h2]
            exact hℓp
        · rw [ite_eq_right hℓp]
          apply Finset.card_eq_zero.mpr
          rw [Finset.filter_eq_empty_iff]
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          intro hfi
          apply hℓp
          have h1 := congrArg Prod.fst hfi
          have h2 := congrArg Prod.snd hfi
          simp only [] at h1 h2
          rw [← h1, ← h2]
          exact hi
      set H : Finset (F × F) := univ.filter fun p => 3 ≤ OddLoss.mu D Cv p with hHdef
      have hhigh : ∀ p ∈ H, 3 ≤ OddLoss.mu D Cv p := by
        intro p hp
        rw [hHdef] at hp
        exact (Finset.mem_filter.mp hp).2
      have hon_line : ∀ ℓ : Option F × F,
          #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2) ≤ Fintype.card F := by
        intro ℓ
        calc #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2)
            ≤ #(OddLoss.fib ℓ.1 ℓ.2) :=
              Finset.card_le_card fun p hp => by
                simp only [Finset.mem_filter] at hp
                rw [OddLoss.mem_fib]
                exact hp.2
          _ = Fintype.card F := OddLoss.card_fib _ _
      by_cases hheavy : ∃ ℓ ∈ L, σ < x ℓ
      · obtain ⟨ℓ, hℓL, hℓx⟩ := hheavy
        have hxpos : 1 ≤ x ℓ := hx1 ℓ hℓL
        have hxle : x ℓ ≤ m := by
          rw [← hsumx]
          exact Finset.single_le_sum (fun ℓ' _ => Nat.zero_le _) hℓL
        have hm'card : Fintype.card {i : I // (D i, Cv i) ≠ ℓ} = m - x ℓ := by
          have h1 : Fintype.card {i : I // (D i, Cv i) = ℓ} = x ℓ := by
            rw [Fintype.card_subtype]
            exact (hx_eq ℓ).symm
          have h2 := Fintype.card_subtype_compl (fun i : I => (D i, Cv i) = ℓ)
          rw [hcard, h1] at h2
          exact h2
        have hm'lt : Fintype.card {i : I // (D i, Cv i) ≠ ℓ} < m := by omega
        set K' : ℕ := Fintype.card {i : I // (D i, Cv i) ≠ ℓ} / 3 with hK'def
        set σ' : ℕ := Fintype.card {i : I // (D i, Cv i) ≠ ℓ} % 3 with hσ'def
        have hσ' : σ' < 3 := Nat.mod_lt _ (by norm_num)
        have hm'eq : Fintype.card {i : I // (D i, Cv i) ≠ ℓ} = K' * 3 + σ' := by
          rw [hK'def, hσ'def, mul_comm]
          exact (Nat.div_add_mod _ _).symm
        have hK'lt : K' < K := by omega
        have hIH := IH (Fintype.card {i : I // (D i, Cv i) ≠ ℓ}) hm'lt
          (fun j : {i : I // (D i, Cv i) ≠ ℓ} => D j.1)
          (fun j : {i : I // (D i, Cv i) ≠ ℓ} => Cv j.1)
          hσ' rfl hm'eq (by omega)
        have hsplitH : #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2)
            + #(H.filter fun p => ¬ OddLoss.pr ℓ.1 p = ℓ.2) = #H :=
          Finset.card_filter_add_card_filter_not (fun p => OddLoss.pr ℓ.1 p = ℓ.2)
        have hon : #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2)
            ≤ Fintype.card F := hon_line ℓ
        have hoff : #(H.filter fun p => ¬ OddLoss.pr ℓ.1 p = ℓ.2)
            ≤ K' * Fintype.card F := by
          refine le_trans (Finset.card_le_card ?_) hIH
          intro p hp
          simp only [Finset.mem_filter] at hp
          obtain ⟨hpH, hoffp⟩ := hp
          have hhighp : 3 ≤ OddLoss.mu D Cv p := hhigh p hpH
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hmu_eq : OddLoss.mu (fun j : {i : I // (D i, Cv i) ≠ ℓ} => D j.1)
                (fun j : {i : I // (D i, Cv i) ≠ ℓ} => Cv j.1) p
              = OddLoss.mu D Cv p := by
            unfold OddLoss.mu
            have h1 : #(univ.filter fun j : {i : I // (D i, Cv i) ≠ ℓ} =>
                  OddLoss.pr (D j.1) p = Cv j.1)
                = #(univ.filter fun i : I => (D i, Cv i) ≠ ℓ
                    ∧ OddLoss.pr (D i) p = Cv i) := by
              refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                exact ⟨j.2, hj⟩
              · intro j1 _ j2 _ h
                exact Subtype.ext h
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact ⟨⟨i, hi.1⟩, by simp [hi.2], rfl⟩
            rw [h1]
            congr 1
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨-, hpr⟩
              exact hpr
            · intro hpr
              refine ⟨?_, hpr⟩
              intro hfi
              apply hoffp
              have h1 := congrArg Prod.fst hfi
              have h2 := congrArg Prod.snd hfi
              simp only [] at h1 h2
              rw [← h1, ← h2]
              exact hpr
          rw [hmu_eq]
          exact hhighp
        have hmul : (K' + 1) * Fintype.card F ≤ K * Fintype.card F :=
          Nat.mul_le_mul_right _ (by omega)
        have hexpand : (K' + 1) * Fintype.card F
            = K' * Fintype.card F + Fintype.card F := by ring
        show #H ≤ K * Fintype.card F
        omega
      · push Not at hheavy
        have hxσ : ∀ ℓ ∈ L, x ℓ ≤ σ := hheavy
        interval_cases σ
        · -- σ = 0: cap impossible
          have hmpos : 0 < m := by omega
          have hIpos : 0 < Fintype.card I := by omega
          obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp hIpos
          have hℓL : (D i, Cv i) ∈ L := by
            rw [hLdef]
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have h1 := hx1 _ hℓL
          have h2 := hxσ _ hℓL
          omega
        · -- σ = 1: all multiplicities 1, ordered pair count
          have hxeq1 : ∀ ℓ ∈ L, x ℓ = 1 := by
            intro ℓ hℓ
            have h1 := hx1 ℓ hℓ
            have h2 := hxσ ℓ hℓ
            omega
          have hLcard : #L = m := by
            calc #L = ∑ _ℓ ∈ L, 1 := by simp
              _ = ∑ ℓ ∈ L, x ℓ :=
                  Finset.sum_congr rfl fun ℓ hℓ => (hxeq1 ℓ hℓ).symm
              _ = m := hsumx
          have hmu_eq : ∀ p : F × F, OddLoss.mu D Cv p
              = #(L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) := by
            intro p
            calc OddLoss.mu D Cv p
                = ∑ ℓ ∈ L, if OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0 := hmu p
              _ = ∑ ℓ ∈ L, if OddLoss.pr ℓ.1 p = ℓ.2 then 1 else 0 := by
                  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                  by_cases hℓp : OddLoss.pr ℓ.1 p = ℓ.2 <;> simp [hℓp, hxeq1 ℓ hℓ]
              _ = #(L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) :=
                  sum_ite_eq_card _ _
          have hbudget1 : (∑ p ∈ H, #(L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                * (#(L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1))
              ≤ #L * (#L - 1) :=
            ordered_pair_le H L
              (fun s _ t _ hst => uniq H hst)
          have h6 : 6 * #H ≤ m * (m - 1) := by
            calc 6 * #H = ∑ _p ∈ H, 6 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ p ∈ H, #(L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                    * (#(L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1) := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hc : 3 ≤ #(L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) := by
                    rw [← hmu_eq p]
                    exact hhigh p hp
                  calc 6 = 3 * 2 := by norm_num
                    _ ≤ #(L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                        * (#(L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1) :=
                        Nat.mul_le_mul hc (by omega)
              _ ≤ #L * (#L - 1) := hbudget1
              _ = m * (m - 1) := by rw [hLcard]
          have hKq : 3 * K * (3 * K + 3) ≤ 6 * (K * Fintype.card F) := by
            calc 3 * K * (3 * K + 3) ≤ 3 * K * (2 * Fintype.card F) :=
                  Nat.mul_le_mul_left _ (by omega)
              _ = 6 * (K * Fintype.card F) := by ring
          have h6' : 6 * #H ≤ (K * 3 + 1) * (K * 3) := by
            have h := h6
            rw [hm] at h
            simpa using h
          show #H ≤ K * Fintype.card F
          exact final_sigma1 _ _ _ h6' hKq
        · -- σ = 2: type-weighted budgets
          have hx12 : ∀ ℓ ∈ L, x ℓ = 1 ∨ x ℓ = 2 := by
            intro ℓ hℓ
            have h1 := hx1 ℓ hℓ
            have h2 := hxσ ℓ hℓ
            omega
          set S : Finset (Option F × F) := L.filter fun ℓ => x ℓ = 1 with hSdef
          set T : Finset (Option F × F) := L.filter fun ℓ => x ℓ = 2 with hTdef
          have hS1 : ∀ ℓ ∈ S, x ℓ = 1 := by
            intro ℓ hℓ
            rw [hSdef] at hℓ
            exact (Finset.mem_filter.mp hℓ).2
          have hT2 : ∀ ℓ ∈ T, x ℓ = 2 := by
            intro ℓ hℓ
            rw [hTdef] at hℓ
            exact (Finset.mem_filter.mp hℓ).2
          have hSL : ∀ ℓ ∈ S, ℓ ∈ L := by
            intro ℓ hℓ
            rw [hSdef] at hℓ
            exact (Finset.mem_filter.mp hℓ).1
          have hTL : ∀ ℓ ∈ T, ℓ ∈ L := by
            intro ℓ hℓ
            rw [hTdef] at hℓ
            exact (Finset.mem_filter.mp hℓ).1
          have hsplit : ∀ f : Option F × F → ℕ,
              (∑ ℓ ∈ L, f ℓ) = (∑ ℓ ∈ S, f ℓ) + ∑ ℓ ∈ T, f ℓ := by
            intro f
            have hT' : L.filter (fun ℓ => ¬ x ℓ = 1) = T := by
              rw [hTdef]
              ext ℓ
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hℓL, hℓ1⟩
                rcases hx12 ℓ hℓL with h | h
                · exact absurd h hℓ1
                · exact ⟨hℓL, h⟩
              · rintro ⟨hℓL, hℓ2⟩
                exact ⟨hℓL, by omega⟩
            calc (∑ ℓ ∈ L, f ℓ)
                = (∑ ℓ ∈ L.filter (fun ℓ => x ℓ = 1), f ℓ)
                  + ∑ ℓ ∈ L.filter (fun ℓ => ¬ x ℓ = 1), f ℓ :=
                  (Finset.sum_filter_add_sum_filter_not L (fun ℓ => x ℓ = 1) f).symm
              _ = (∑ ℓ ∈ S, f ℓ) + ∑ ℓ ∈ T, f ℓ := by rw [hT']
          set n1 : ℕ := #S with hn1def
          set tt : ℕ := #T with httdef
          have hn : n1 + 2 * tt = 3 * K + 2 := by
            have h1 : (∑ ℓ ∈ S, x ℓ) = n1 := by
              rw [Finset.sum_congr rfl fun ℓ hℓ => hS1 ℓ hℓ]
              simp [hn1def]
            have h2 : (∑ ℓ ∈ T, x ℓ) = 2 * tt := by
              rw [Finset.sum_congr rfl fun ℓ hℓ => hT2 ℓ hℓ, Finset.sum_const,
                smul_eq_mul, mul_comm]
            have h3 := hsplit x
            rw [hsumx, h1, h2] at h3
            omega
          have hmu_eq : ∀ p : F × F, OddLoss.mu D Cv p
              = 2 * #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                + #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) := by
            intro p
            have hSsum : (∑ ℓ ∈ S, if OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0)
                = #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) := by
              have h1 : (∑ ℓ ∈ S, if OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0)
                  = ∑ ℓ ∈ S, if OddLoss.pr ℓ.1 p = ℓ.2 then 1 else 0 := by
                refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                by_cases hℓp : OddLoss.pr ℓ.1 p = ℓ.2 <;> simp [hℓp, hS1 ℓ hℓ]
              rw [h1, sum_ite_eq_card]
            have hTsum : (∑ ℓ ∈ T, if OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0)
                = 2 * #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) := by
              have h1 : (∑ ℓ ∈ T, if OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0)
                  = ∑ ℓ ∈ T, if OddLoss.pr ℓ.1 p = ℓ.2 then 2 else 0 := by
                refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                by_cases hℓp : OddLoss.pr ℓ.1 p = ℓ.2 <;> simp [hℓp, hT2 ℓ hℓ]
              rw [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            rw [hmu p, hsplit (fun ℓ => if OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0),
              hSsum, hTsum, add_comm]
          -- budgets
          have hSab : (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                * #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)) ≤ tt * n1 :=
            pair_le H T S
              (fun s hs t ht => uniq H (by
                intro hst
                subst hst
                have h1 := hT2 s hs
                have h2 := hS1 s ht
                omega))
          have hSa : (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
              ≤ tt * Fintype.card F :=
            incid_le H T _
              (fun ℓ _ => hon_line ℓ)
          have hSb : (∑ p ∈ H, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
              ≤ n1 * ((3 * K + 1) / 2) := by
            rw [incid_eq H S]
            calc (∑ ℓ ∈ S, #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2))
                ≤ ∑ _ℓ ∈ S, (3 * K + 1) / 2 := by
                  refine Finset.sum_le_sum fun ℓ hℓ => ?_
                  have hℓL : ℓ ∈ L := hSL ℓ hℓ
                  have hxℓ : x ℓ = 1 := hS1 ℓ hℓ
                  have hbud := hbudget H L x (OddLoss.mu D Cv) hmu
                    (fun s _ t _ hst => uniq H hst) hℓL
                  rw [hxℓ, hsumx] at hbud
                  have hlower : 2 * #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2)
                      ≤ ∑ p ∈ H, if OddLoss.pr ℓ.1 p = ℓ.2
                          then OddLoss.mu D Cv p - 1 else 0 := by
                    calc 2 * #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2)
                        = ∑ p ∈ H, if OddLoss.pr ℓ.1 p = ℓ.2 then 2 else 0 := by
                          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
                            mul_comm]
                      _ ≤ ∑ p ∈ H, if OddLoss.pr ℓ.1 p = ℓ.2
                            then OddLoss.mu D Cv p - 1 else 0 := by
                          refine Finset.sum_le_sum fun p hp => ?_
                          by_cases hpℓ : OddLoss.pr ℓ.1 p = ℓ.2
                          · rw [ite_eq_left hpℓ, ite_eq_left hpℓ]
                            have hh := hhigh p hp
                            omega
                          · rw [ite_eq_right hpℓ, ite_eq_right hpℓ]
                  omega
              _ = n1 * ((3 * K + 1) / 2) := by
                  rw [Finset.sum_const, smul_eq_mul]
          have hSbb : (∑ p ∈ H, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                * (#(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1))
              ≤ n1 * (n1 - 1) :=
            ordered_pair_le H S
              (fun s _ t _ hst => uniq H hst)
          have hSaa : (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                * (#(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1))
              ≤ tt * (tt - 1) :=
            ordered_pair_le H T
              (fun s _ t _ hst => uniq H hst)
          -- per-point inequalities, summed
          have hper1 : ∀ p ∈ H, 6
              ≤ #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                  * #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                + 3 * #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                + 2 * #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) := by
            intro p hp
            have hh : 3 ≤ 2 * #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                + #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) := by
              rw [← hmu_eq p]
              exact hhigh p hp
            set A := #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) with hAdef
            set B := #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) with hBdef
            clear_value A B
            by_cases hA : A = 0
            · subst hA
              simp only [mul_zero, add_zero, zero_add] at hh ⊢
              omega
            · by_cases hA1 : A = 1
              · subst hA1
                simp only [one_mul, mul_one] at hh ⊢
                omega
              · have hA2 : 2 ≤ A := by omega
                omega
          have hper2 : ∀ p ∈ H, 6
              ≤ #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                  * (#(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1)
                + 6 * #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) := by
            intro p hp
            have hh : 3 ≤ 2 * #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                + #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) := by
              rw [← hmu_eq p]
              exact hhigh p hp
            set A := #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) with hAdef
            set B := #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) with hBdef
            clear_value A B
            by_cases hA : A = 0
            · subst hA
              simp only [mul_zero, add_zero, zero_add] at hh ⊢
              calc 6 = 3 * 2 := by norm_num
                _ ≤ B * (B - 1) := Nat.mul_le_mul hh (by omega)
            · have hA1 : 1 ≤ A := by omega
              omega
          have hsum1 : 6 * #H
              ≤ (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                    * #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
                + 3 * (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
                + 2 * (∑ p ∈ H, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)) := by
            calc 6 * #H = ∑ _p ∈ H, 6 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ p ∈ H, (#(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                      * #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                    + 3 * #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                    + 2 * #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)) :=
                  Finset.sum_le_sum hper1
              _ = (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                      * #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
                  + 3 * (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
                  + 2 * (∑ p ∈ H, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)) := by
                  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                    ← Finset.mul_sum, ← Finset.mul_sum]
          have hsum2 : 6 * #H
              ≤ (∑ p ∈ H, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                    * (#(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1))
                + 6 * (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)) := by
            calc 6 * #H = ∑ _p ∈ H, 6 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ p ∈ H, (#(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                      * (#(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1)
                    + 6 * #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)) :=
                  Finset.sum_le_sum hper2
              _ = (∑ p ∈ H, #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                      * (#(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1))
                  + 6 * (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          by_cases hsp : K = 1 ∧ tt = 2
          · obtain ⟨hK1, htt2⟩ := hsp
            have hn1eq : n1 = 1 := by omega
            have hper3 : ∀ p ∈ H, 2
                ≤ 2 * (#(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                      * #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
                  + #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                      * (#(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1) := by
              intro p hp
              have hh : 3 ≤ 2 * #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                  + #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) := by
                rw [← hmu_eq p]
                exact hhigh p hp
              have hAle : #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) ≤ 2 := by
                calc #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) ≤ #T :=
                      Finset.card_le_card (Finset.filter_subset _ _)
                  _ = 2 := htt2
              have hBle : #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) ≤ 1 := by
                calc #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) ≤ #S :=
                      Finset.card_le_card (Finset.filter_subset _ _)
                  _ = 1 := hn1eq
              set A := #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) with hAdef
              set B := #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) with hBdef
              clear_value A B
              interval_cases A <;> interval_cases B <;> omega
            have hsum3 : 2 * #H
                ≤ 2 * (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                      * #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
                  + (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                      * (#(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1)) := by
              calc 2 * #H = ∑ _p ∈ H, 2 := by
                    rw [Finset.sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ p ∈ H, (2 * (#(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                          * #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
                      + #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                          * (#(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1)) :=
                    Finset.sum_le_sum hper3
                _ = 2 * (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                          * #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2))
                    + (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                          * (#(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) - 1)) := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have hq4 : 4 ≤ Fintype.card F := by
              linarith only [hm, hmq, hK1]
            show #H ≤ K * Fintype.card F
            exact final_special _ _ _ _ _ _ _ hsum3 hSab hSaa htt2 hn1eq hK1 hq4
          · have harith := arith K tt n1 (Fintype.card F) hK hn (by omega) hsp
            show #H ≤ K * Fintype.card F
            rcases harith with h1 | h2
            · have hSab' : (∑ p ∈ H, #(T.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)
                    * #(S.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2)) ≤ n1 * tt := by
                rw [mul_comm]
                exact hSab
              have h1n : n1 * tt + 3 * (tt * Fintype.card F)
                    + 2 * (n1 * ((3 * K + 1) / 2))
                  ≤ 6 * (K * Fintype.card F) + 5 := by
                linarith only [h1]
              exact final_b1 _ _ _ _ _ _ _ _ _ hsum1 hSab' hSa hSb h1n
            · have h2n : n1 * (n1 - 1) + 6 * (tt * Fintype.card F)
                    ≤ 6 * (K * Fintype.card F) + 5 := by
                linarith only [h2]
              exact final_b2 _ _ _ _ _ _ _ hsum2 hSbb hSa h2n

theorem plane_upper_r3 {I : Type} [Fintype I] (D : I → Option F) (Cv : I → F)
    {K σ : ℕ} (hσ : σ < 3)
    (hm : Fintype.card I = K * 3 + σ)
    (hmq : Fintype.card I + 2 ≤ 2 * Fintype.card F) :
    #(univ.filter fun p => 3 ≤ OddLoss.mu D Cv p) ≤ K * Fintype.card F :=
  plane_aux (Fintype.card I) D Cv hσ rfl hm hmq

end Plane

end AffineK3

open Finset CoreDefinitions ProximityGap

-- Exact caError = K/q in the r = 3 sub-band of #3970's open band
-- (t+1 = 3K+sigma, r = t+1-e = 3, sigma in {1,2}, K>=1, q<t+1, t+3<=2q,
-- ell>=2; no oddness needed). Overlap: K=1 is already in #5018 (K=1 band);
-- the new content is K>=2, r=3, beyond PR2 (r>=4). Sigma=0 is excluded
-- (divisibility case of #3790).
theorem result {ι : Type} [Fintype ι] {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] (δf δi : NNReal) (ℓ : ℕ) (C : LinearCode ι F) (e t q : ℕ)
    (ε : ENNReal)
    (he : e = ⌊(δf : ℝ) * Fintype.card ι⌋₊) (ht : t = ⌊(δi : ℝ) * Fintype.card ι⌋₊)
    (hq : q = Fintype.card F)
    (hε : ε = caError (AffineSpaceGenerator F ℓ) (C : Set (ι → F)) δf δi)
    (hℓ : 2 ≤ ℓ) (hlt : e < t)
    (hd : (ℓ + 2) * e < Code.dist (C : Set (ι → F)))
    (hd2 : 2 * t + 2 ≤ Code.dist (C : Set (ι → F)))
    (K σ : ℕ) (_hK : 1 ≤ K) (hr : t + 1 - e = 3)
    (hm : t + 1 = K * 3 + σ) (hσ1 : 1 ≤ σ) (hσ : σ < 3)
    (hqm : q < t + 1) (hmq : t + 3 ≤ 2 * q) :
    ε = (K : ENNReal) / (q : ENNReal) := by
  have R := B_11375dfbd13609e07352a7decb8cd29112f8e0274d375aefad33797f3567ad89.AffineLossLong.result
    δf δi ℓ C e t q ε he ht hq hε (by omega) hlt hd hd2
  obtain ⟨h1, h2, -, -, -, -⟩ := R
  have hqF : Fintype.card F = q := hq.symm
  have hqpos : 0 < q := hqF ▸ Fintype.card_pos
  have hdiv : (t + 1) / (t + 1 - e) = K := by
    rw [hr]
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  have hKq : K < q := by omega
  have hmin : min ((t + 1) / (t + 1 - e)) q = K := by
    rw [hdiv]
    exact min_eq_left (le_of_lt hKq)
  rw [hmin] at h2
  refine le_antisymm ?_ h2
  rw [h1]
  refine iSup_le fun a => iSup_le fun b => iSup_le fun ha => ?_
  rw [← Nat.cast_pow]
  refine B_11375dfbd13609e07352a7decb8cd29112f8e0274d375aefad33797f3567ad89.AffineLossLong.nat_div_le
    _ _ _ _ (pow_pos hqpos ℓ) hqpos ?_
  obtain ⟨u, v, huv⟩ := B_3970.OddLoss.exists_uv' a ha (Or.inr (by
    rw [Fintype.card_fin, hqF]
    nlinarith only [hqm, hmq, sq_nonneg (q - 1)]))
  have hfb := B_3970.OddLoss.fibre_bound (r := t + 1 - e) (X := K * q) a b u v huv
    (fun D Cv => by
      have hplane := AffineK3.plane_upper_r3 (F := F) D Cv hσ
        (by rw [Fintype.card_fin]; exact hm)
        (by rw [Fintype.card_fin, hqF]; omega)
      rw [hqF] at hplane
      rwa [hr])
  rw [hqF] at hfb
  refine Nat.le_of_mul_le_mul_right (a := _ * q) ?_ hqpos
  calc _ = _ * q ^ 2 := by ring
    _ ≤ K * q * q ^ ℓ := hfb
    _ = _ := by ring
