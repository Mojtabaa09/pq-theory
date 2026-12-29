import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
open Polynomial Finset
namespace GapTwoLocator
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h2 : (2:F)=0)
variable {k : ℕ} {h : F[X]}

noncomputable def agree (h p : F[X]) : Finset F := Finset.univ.filter (fun x => p.eval x = h.eval x)
noncomputable def loc (T : Finset F) (t : F) : F[X] := (X + C t) * ∏ x ∈ T, (X + C x)
def PairCond (k : ℕ) (h : F[X]) (T : Finset F) (t : F) : Prop :=
  T.card = k+1 ∧ (∏ x ∈ T, (X + C x : F[X])).coeff k = h.coeff (k+1) + t ∧
  (∏ x ∈ T, (X + C x : F[X])).coeff (k-1) = h.coeff k + h.coeff (k+1)*t + t^2

lemma prod_monic (T : Finset F) : (∏ x ∈ T, (X + C x : F[X])).Monic :=
  monic_prod_of_monic _ _ (fun x _ => monic_X_add_C x)
lemma prod_natDegree (T : Finset F) : (∏ x ∈ T, (X + C x : F[X])).natDegree = T.card := by
  rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_add_C x)]; simp
lemma loc_monic (T : Finset F) (t : F) : (loc T t).Monic :=
  Monic.mul (by simpa using monic_X_add_C t) (prod_monic T)
lemma loc_natDegree (T : Finset F) (t : F) (hT : T.card = k+1) :
    (loc T t).natDegree = k+2 := by
  unfold loc
  rw [natDegree_mul (by simpa using (monic_X_add_C t).ne_zero) (prod_monic T).ne_zero,
    natDegree_X_add_C, prod_natDegree, hT]; omega
lemma loc_coeff_succ (T : Finset F) (t : F) (hT : T.card = k+1) :
    (loc T t).coeff (k+1) = (∏ x ∈ T, (X + C x : F[X])).coeff k + t := by
  have htop : (∏ x ∈ T, (X + C x : F[X])).coeff (k+1) = 1 := by
    rw [← hT, ← prod_natDegree]; exact (prod_monic T).coeff_natDegree
  unfold loc
  rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul, htop, mul_one, add_comm]
lemma loc_coeff (T : Finset F) (t : F) (hk : 1 ≤ k) :
    (loc T t).coeff k = (∏ x ∈ T, (X + C x : F[X])).coeff (k-1)
      + t * (∏ x ∈ T, (X + C x : F[X])).coeff k := by
  unfold loc
  rw [add_mul, coeff_add, coeff_C_mul]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
  simp [coeff_X_mul]
lemma add_self_char2 (h2 : (2:F)=0) (t : F) : t + t = 0 := by
  have : t + t = 2 * t := by ring
  rw [this, h2, zero_mul]
lemma forward (h2 : (2:F)=0) (T : Finset F) (t : F) (hk : 1 ≤ k) (hh : h.Monic) (hd : h.natDegree = k+2)
    (hc : PairCond k h T t) :
    agree h (h - loc T t) = insert t T ∧ (h - loc T t).natDegree < k := by
  obtain ⟨hT, h1, h2c⟩ := hc
  have hloc1 : (loc T t).coeff (k+1) = h.coeff (k+1) := by
    rw [loc_coeff_succ T t hT, h1, add_assoc, add_self_char2 h2 t, add_zero]
  have hloc0 : (loc T t).coeff k = h.coeff k := by
    rw [loc_coeff T t hk, h2c, h1]
    have e1 : t * (h.coeff (k+1) + t) = h.coeff (k+1) * t + t^2 := by ring
    rw [e1]; linear_combination (h.coeff (k+1) * t + t^2) * h2
  constructor
  · ext x
    simp only [agree, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hx
      have hloc : (loc T t).eval x = 0 := by
        have : (h - loc T t).eval x = h.eval x := hx
        simp only [eval_sub] at this
        have := congrArg (· + (loc T t).eval x) this
        simpa [add_self_char2 h2 ((loc T t).eval x)] using this.symm
      unfold loc at hloc
      simp only [eval_mul, eval_add, eval_X, eval_C, eval_prod] at hloc
      rcases mul_eq_zero.mp hloc with hxt | hprod
      · left; linear_combination hxt - t * h2
      · right
        by_contra hxT
        exact (Finset.prod_ne_zero_iff.mpr (fun y hy => by
          intro hxy; apply hxT
          have hxy' : x = y := by linear_combination hxy - y * h2
          rw [hxy']; exact hy)) hprod
    · intro hx
      have hloc : (loc T t).eval x = 0 := by
        unfold loc
        simp only [eval_mul, eval_add, eval_X, eval_C, eval_prod]
        rcases hx with rfl | hxT
        · rw [add_self_char2 h2 x, zero_mul]
        · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hxT (by simp [add_self_char2 h2 x]))
      simp [eval_sub, hloc]
  · by_cases hp0 : h - loc T t = 0
    · rw [hp0]; simp; omega
    · rw [natDegree_lt_iff_degree_lt hp0]
      rw [degree_lt_iff_coeff_zero]
      intro n hn
      rw [coeff_sub]
      by_cases hn2 : n = k+2
      · subst hn2
        have hh1 : h.coeff (k+2) = 1 := by rw [← hd]; exact hh.coeff_natDegree
        have hl1 : (loc T t).coeff (k+2) = 1 := by
          rw [← loc_natDegree T t hT]; exact (loc_monic T t).coeff_natDegree
        rw [hh1, hl1, sub_self]
      by_cases hn1 : n = k+1
      · subst hn1; rw [hloc1, sub_self]
      by_cases hn0 : n = k
      · subst hn0; rw [hloc0, sub_self]
      · have hhn : h.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (p := h) (by omega)
        have hln : (loc T t).coeff n = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [loc_natDegree T t hT]; omega)
        rw [hhn, hln, sub_self]
lemma neg_eq_self (h2 : (2:F)=0) (x : F) : -x = x := by
  have := add_self_char2 h2 x; linear_combination -this
lemma pairCond_of_loc_eq (h2 : (2:F)=0) (hk : 1 ≤ k) {p : F[X]} (hp : p.natDegree < k)
    {T : Finset F} {t : F} (hT : T.card = k+1) (hloc : loc T t = h - p) :
    PairCond k h T t ∧ p = h - loc T t := by
  have hc1 : (h-p).coeff (k+1) = h.coeff (k+1) := by
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (p := p) (by omega), sub_zero]
  have hc0 : (h-p).coeff k = h.coeff k := by
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt hp, sub_zero]
  have e1 : (∏ x ∈ T, (X + C x : F[X])).coeff k + t = h.coeff (k+1) := by
    rw [← loc_coeff_succ T t hT, hloc, hc1]
  have h1 : (∏ x ∈ T, (X + C x : F[X])).coeff k = h.coeff (k+1) + t := by
    linear_combination e1 - t * h2
  have e0 : (∏ x ∈ T, (X + C x : F[X])).coeff (k-1)
      + t * (∏ x ∈ T, (X + C x : F[X])).coeff k = h.coeff k := by
    rw [← loc_coeff T t hk, hloc, hc0]
  rw [h1] at e0
  refine ⟨⟨hT, h1, ?_⟩, by rw [hloc]; abel⟩
  linear_combination e0 - (t * (h.coeff (k+1) + t)) * h2
lemma sub_monic_natDegree (hk : 1 ≤ k) (hh : h.Monic) (hd : h.natDegree = k+2)
    {p : F[X]} (hp : p.natDegree < k) :
    (h-p).Monic ∧ (h-p).natDegree = k+2 := by
  have htop : (h-p).coeff (k+2) = 1 := by
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (p := p) (by omega), sub_zero, ← hd]
    exact hh.coeff_natDegree
  have hle : (h-p).natDegree ≤ k+2 :=
    (natDegree_sub_le h p).trans (by rw [hd]; exact max_le (le_refl _) (by omega))
  have hdeg : (h-p).natDegree = k+2 :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [htop]; exact one_ne_zero)
  exact ⟨by unfold Monic leadingCoeff; rw [hdeg, htop], hdeg⟩
lemma agree_subset_roots (h2 : (2:F)=0) {p : F[X]} (hq : h - p ≠ 0) :
    agree h p ⊆ (h-p).roots.toFinset := by
  intro x hx
  simp only [agree, mem_filter, mem_univ, true_and] at hx
  rw [Multiset.mem_toFinset, mem_roots hq]
  simp only [IsRoot, eval_sub]
  linear_combination -hx
lemma prod_agree_dvd (h2 : (2:F)=0) {p : F[X]} (hq : h - p ≠ 0) :
    (∏ x ∈ agree h p, (X + C x : F[X])) ∣ h - p := by
  have hle : (agree h p).val ≤ (h-p).roots := by
    rw [Multiset.le_iff_count]; intro x
    by_cases hx : x ∈ agree h p
    · have : Multiset.count x (agree h p).val = 1 := Multiset.count_eq_one_of_mem (agree h p).nodup hx
      rw [this]
      exact Multiset.one_le_count_iff_mem.mpr
        (Multiset.mem_toFinset.mp (agree_subset_roots h2 hq hx))
    · simp [hx]
  have := (Multiset.prod_X_sub_C_dvd_iff_le_roots hq (agree h p).val).mpr hle
  have heq : (∏ x ∈ agree h p, (X + C x : F[X]))
      = ((agree h p).val.map fun x => X - C x).prod := by
    rw [Finset.prod]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    rw [show X + C x = X - C x by rw [sub_eq_add_neg, ← C_neg, neg_eq_self h2]]
  rw [heq]; exact this
lemma converse_succ (h2 : (2:F)=0) (hk : 1 ≤ k) (hh : h.Monic) (hd : h.natDegree = k+2)
    {p : F[X]} (hp : p.natDegree < k) (hc : (agree h p).card = k+1) :
    ∃ t ∈ agree h p, PairCond k h (agree h p) t ∧ p = h - loc (agree h p) t := by
  obtain ⟨hqm, hqd⟩ := sub_monic_natDegree hk hh hd hp
  obtain ⟨q0, hq0⟩ := prod_agree_dvd h2 hqm.ne_zero
  have hq0m : q0.Monic := (prod_monic _).of_mul_monic_left (hq0 ▸ hqm)
  have hq0d : q0.natDegree = 1 := by
    have := congrArg natDegree hq0
    rw [hqd, (prod_monic _).natDegree_mul' hq0m.ne_zero, prod_natDegree, hc] at this
    omega
  obtain ⟨t, htq⟩ : ∃ t, q0 = X + C t := ⟨q0.coeff 0, hq0m.eq_X_add_C hq0d⟩
  refine ⟨t, ?_, ?_⟩
  · have heval : (h-p).eval t = 0 := by
      rw [hq0, htq]
      simp [eval_mul, add_self_char2 h2]
    simp only [agree, mem_filter, mem_univ, true_and]
    simp only [eval_sub] at heval
    linear_combination -heval
  · apply pairCond_of_loc_eq h2 hk hp hc
    unfold loc
    rw [mul_comm, ← htq]; exact hq0.symm
lemma converse_top (h2 : (2:F)=0) (hk : 1 ≤ k) (hh : h.Monic) (hd : h.natDegree = k+2)
    {p : F[X]} (hp : p.natDegree < k) (hc : (agree h p).card = k+2) :
    (∏ x ∈ agree h p, (X + C x : F[X])) = h - p ∧
    ∀ t ∈ agree h p, PairCond k h ((agree h p).erase t) t ∧
      p = h - loc ((agree h p).erase t) t := by
  obtain ⟨hqm, hqd⟩ := sub_monic_natDegree hk hh hd hp
  obtain ⟨q0, hq0⟩ := prod_agree_dvd h2 hqm.ne_zero
  have hq0m : q0.Monic := (prod_monic _).of_mul_monic_left (hq0 ▸ hqm)
  have hq0d : q0.natDegree = 0 := by
    have := congrArg natDegree hq0
    rw [hqd, (prod_monic _).natDegree_mul' hq0m.ne_zero, prod_natDegree, hc] at this
    omega
  have hprod : (∏ x ∈ agree h p, (X + C x : F[X])) = h - p := by
    rw [hq0, eq_one_of_monic_natDegree_zero hq0m hq0d, mul_one]
  refine ⟨hprod, fun t ht => ?_⟩
  apply pairCond_of_loc_eq h2 hk hp
  · rw [card_erase_of_mem ht, hc]; omega
  · unfold loc
    rw [mul_prod_erase (agree h p) (fun x => X + C x) ht, hprod]
noncomputable def pairs (k : ℕ) (h : F[X]) : Finset (Finset F × F) :=
  ((univ.powersetCard (k+1)) ×ˢ univ).filter (fun q =>
    q.1.card = k+1 ∧ (∏ x ∈ q.1, (X + C x : F[X])).coeff k = h.coeff (k+1) + q.2 ∧
    (∏ x ∈ q.1, (X + C x : F[X])).coeff (k-1)
      = h.coeff k + h.coeff (k+1) * q.2 + q.2 ^ 2)
noncomputable def phi (h : F[X]) (q : Finset F × F) : F[X] := h - loc q.1 q.2
noncomputable def Nm (k : ℕ) (α β : F) : ℕ :=
  ((univ.powersetCard (k+1)).filter (fun S : Finset F =>
    ∑ x ∈ S, x = α ∧ (∏ x ∈ S, (X + C x : F[X])).coeff (k-1) = β)).card
lemma prod_coeff_pred (h2 : (2:F)=0) (T : Finset F) (hT : T.card = k+1) :
    (∏ x ∈ T, (X + C x : F[X])).coeff k = ∑ x ∈ T, x := by
  have heq : (∏ x ∈ T, (X + C x : F[X])) = ∏ x ∈ T, (X - C (-x) : F[X]) := by
    apply prod_congr rfl; intro x _
    rw [sub_eq_add_neg, ← C_neg, neg_neg]
  rw [heq]
  have := prod_X_sub_C_coeff_card_pred T (fun x => -x) (by rw [hT]; omega)
  rw [hT] at this
  simp only [Nat.add_sub_cancel] at this
  rw [this]
  simp [neg_eq_self h2]
lemma pairCond_iff (h2 : (2:F)=0) (T : Finset F) (t : F) :
    PairCond k h T t ↔ T.card = k+1 ∧ ∑ x ∈ T, x = h.coeff (k+1) + t ∧
      (∏ x ∈ T, (X + C x : F[X])).coeff (k-1)
        = h.coeff k + h.coeff (k+1) * t + t ^ 2 := by
  constructor
  · rintro ⟨hT, h1, h2c⟩; exact ⟨hT, by rw [← prod_coeff_pred h2 T hT]; exact h1, h2c⟩
  · rintro ⟨hT, h1, h2c⟩; exact ⟨hT, by rw [prod_coeff_pred h2 T hT]; exact h1, h2c⟩
lemma mem_pairs {q : Finset F × F} :
    q ∈ pairs k h ↔ q.1.card = k+1 ∧ PairCond k h q.1 q.2 := by
  simp [pairs, PairCond, and_assoc]
lemma pairs_card_eq_sum_Nm (h2 : (2:F)=0) :
    (pairs k h).card = ∑ t : F, Nm k (h.coeff (k+1) + t)
      (h.coeff k + h.coeff (k+1) * t + t ^ 2) := by
  rw [card_eq_sum_card_fiberwise (s := pairs k h) (t := univ) (f := Prod.snd)
    (fun q _ => mem_univ q.2)]
  apply sum_congr rfl; intro t _
  unfold Nm
  refine Finset.card_bij' (fun q _ => q.1) (fun T _ => (T, t)) ?hi ?hj ?left ?right
  · intro q hq
    rw [mem_filter, mem_pairs] at hq
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    obtain ⟨-, hs, hc⟩ := (pairCond_iff h2 q.1 q.2).mp hq.1.2
    rw [hq.2] at hs hc
    exact ⟨hq.1.1, hs, hc⟩
  · intro T hT
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hT
    rw [mem_filter, mem_pairs]
    exact ⟨⟨hT.1, (pairCond_iff h2 T t).mpr ⟨hT.1, hT.2.1, hT.2.2⟩⟩, rfl⟩
  · intro q hq
    rw [mem_filter] at hq
    exact Prod.ext rfl hq.2.symm
  · intro T _; rfl
noncomputable def Lc (k : ℕ) (h : F[X]) : ℕ :=
  ((pairs k h).image (phi h) |>.filter (fun p => (agree h p).card = k+2)).card
noncomputable def L2c (k : ℕ) (h : F[X]) : ℕ :=
  ((pairs k h).image (phi h) |>.filter (fun p => (agree h p).card = k+1)).card
lemma fiber_card (h2 : (2:F)=0) (hk : 1 ≤ k) (hh : h.Monic) (hd : h.natDegree = k+2)
    {p : F[X]} (hp : p ∈ (pairs k h).image (phi h)) :
    ((pairs k h).filter (fun q => phi h q = p)).card
      = if (agree h p).card = k+1 then 1 else k+2 := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  rw [mem_pairs] at hq
  obtain ⟨hagree, hpdeg⟩ := forward h2 q.1 q.2 hk hh hd hq.2
  by_cases ht : q.2 ∈ q.1
  · have hc : (agree h (phi h q)).card = k+1 := by
      unfold phi; rw [hagree, insert_eq_of_mem ht]; exact hq.1
    rw [if_pos hc]
    obtain ⟨t0, ht0, hcond, hp_eq⟩ := converse_succ h2 hk hh hd hpdeg (p := phi h q) hc
    have hsing : (pairs k h).filter (fun q' => phi h q' = phi h q)
        = {(agree h (phi h q), t0)} := by
      ext q'
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hq', hphi⟩
        rw [mem_pairs] at hq'
        obtain ⟨hagree', -⟩ := forward h2 q'.1 q'.2 hk hh hd hq'.2
        have hT : q'.1 = agree h (phi h q) := by
          apply eq_of_subset_of_card_le
          · intro x hx
            have : x ∈ insert q'.2 q'.1 := mem_insert_of_mem hx
            rw [← hagree'] at this; unfold phi at hphi; rw [hphi] at this; exact this
          · rw [hq'.1, hc]
        have ht' : q'.2 = t0 := by
          have e1 := hq'.2.2.1; have e2 := hcond.2.1
          rw [hT] at e1
          have : h.coeff (k+1) + q'.2 = h.coeff (k+1) + t0 := by rw [← e1, e2]
          exact add_left_cancel this
        exact Prod.ext hT ht'
      · intro hq'
        subst hq'
        exact ⟨by rw [mem_pairs]; exact ⟨hc, hcond⟩, by dsimp only [phi]; exact hp_eq.symm⟩
    rw [hsing, card_singleton]
  · have hc : (agree h (phi h q)).card = k+2 := by
      unfold phi; rw [hagree, card_insert_of_notMem ht, hq.1]
    rw [if_neg (by omega)]
    obtain ⟨-, htop⟩ := converse_top h2 hk hh hd hpdeg (p := phi h q) hc
    have : ((pairs k h).filter (fun q' => phi h q' = phi h q)).card
        = (agree h (phi h q)).card := by
      refine Finset.card_bij' (fun q' _ => q'.2) (fun t _ => ((agree h (phi h q)).erase t, t))
        ?hi ?hj ?left ?right
      · intro q' hq'
        rw [mem_filter, mem_pairs] at hq'
        obtain ⟨hagree', -⟩ := forward h2 q'.1 q'.2 hk hh hd hq'.1.2
        have : q'.2 ∈ insert q'.2 q'.1 := mem_insert_self _ _
        rw [← hagree'] at this; unfold phi at hq'; rw [hq'.2] at this; exact this
      · intro t ht
        rw [mem_filter, mem_pairs]
        obtain ⟨hcond, hp_eq⟩ := htop t ht
        exact ⟨⟨by rw [card_erase_of_mem ht, hc]; omega, hcond⟩,
          by dsimp only [phi]; exact hp_eq.symm⟩
      · intro q' hq'
        rw [mem_filter, mem_pairs] at hq'
        obtain ⟨hagree', -⟩ := forward h2 q'.1 q'.2 hk hh hd hq'.1.2
        have hnot : q'.2 ∉ q'.1 := by
          intro hmem
          have : (agree h (phi h q')).card = k+1 := by
            unfold phi; rw [hagree', insert_eq_of_mem hmem]; exact hq'.1.1
          rw [hq'.2] at this; omega
        have hT : (agree h (phi h q)).erase q'.2 = q'.1 := by
          rw [← hq'.2]; unfold phi; rw [hagree', erase_insert hnot]
        exact Prod.ext hT rfl
      · intro t _; rfl
    rw [this, hc]
lemma count_identity (h2 : (2:F)=0) (hk : 1 ≤ k) (hh : h.Monic) (hd : h.natDegree = k+2) :
    L2c k h + (k+2) * Lc k h
      = ∑ t : F, Nm k (h.coeff (k+1) + t)
          (h.coeff k + h.coeff (k+1) * t + t ^ 2) := by
  rw [← pairs_card_eq_sum_Nm h2]
  rw [card_eq_sum_card_fiberwise (s := pairs k h)
    (t := (pairs k h).image (phi h)) (f := phi h)
    (fun q hq => mem_image.mpr ⟨q, hq, rfl⟩)]
  have hsplit := sum_filter_add_sum_filter_not ((pairs k h).image (phi h))
    (fun p => (agree h p).card = k+1)
    (fun p => ((pairs k h).filter (fun q => phi h q = p)).card)
  rw [← hsplit]
  unfold L2c Lc
  congr 1
  · rw [sum_congr rfl (g := fun _ => 1) (fun p hp => by
      rw [mem_filter] at hp
      rw [fiber_card h2 hk hh hd hp.1, if_pos hp.2])]
    simp
  · have hfilter : ((pairs k h).image (phi h)).filter
        (fun p => ¬ (agree h p).card = k+1)
        = ((pairs k h).image (phi h)).filter (fun p => (agree h p).card = k+2) := by
      ext p
      simp only [mem_filter]
      constructor
      · rintro ⟨hp, hne⟩
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
        rw [mem_pairs] at hq
        obtain ⟨hagree, -⟩ := forward h2 q.1 q.2 hk hh hd hq.2
        refine ⟨hp, ?_⟩
        unfold phi at hne ⊢; rw [hagree] at hne ⊢
        by_cases ht : q.2 ∈ q.1
        · rw [insert_eq_of_mem ht, hq.1] at hne; exact absurd rfl hne
        · rw [card_insert_of_notMem ht, hq.1]
      · rintro ⟨hp, hc⟩; exact ⟨hp, by omega⟩
    rw [hfilter, sum_congr rfl (g := fun _ => k+2) (fun p hp => by
      rw [mem_filter] at hp
      rw [fiber_card h2 hk hh hd hp.1, if_neg (by omega)])]
    simp [mul_comm]
lemma agree_card_le (p : F[X]) : (agree h p).card ≤ Fintype.card F := by
  unfold agree
  exact (card_filter_le _ _).trans_eq (by simp)
lemma boundary_zero {p : F[X]} (hgt : Fintype.card F < k+1) :
    (agree h p).card ≠ k+1 ∧ (agree h p).card ≠ k+2 := by
  have := agree_card_le (h := h) p; omega
lemma q2_ge_two (hq : Fintype.card F = 2) (hk : 2 ≤ k) {p : F[X]} :
    (agree h p).card ≠ k+1 := (boundary_zero (h := h) (by omega)).1
lemma univ_eq_zero_one (hq : Fintype.card F = 2) (h2 : (2:F)=0) :
    (univ : Finset F) = {0, 1} := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ, hq]
  have h01 : (0:F) ≠ 1 := by
    intro h01
    have h11 : (1:F) + 1 = 0 := by linear_combination h2
    rw [h01] at h11; simp at h11
  simp [h01]
lemma cubic_eval (h2 : (2:F)=0) (hh : h.Monic) (hd : h.natDegree = 3) :
    h.eval 1 + h.eval 0 = 1 + h.coeff 2 + h.coeff 1 := by
  have hform : h = X^3 + C (h.coeff 2) * X^2 + C (h.coeff 1) * X + C (h.coeff 0) := by
    ext n
    by_cases hn : n ≤ 3
    · have h3 : h.coeff 3 = 1 := by rw [← hd]; exact hh.coeff_natDegree
      interval_cases n <;> simp [h3]
    · rw [coeff_eq_zero_of_natDegree_lt (p := h) (by omega)]
      simp [coeff_X_pow, coeff_X, coeff_C, show n ≠ 3 by omega, show n ≠ 2 by omega,
        show (1:ℕ) ≠ n by omega, show n ≠ 0 by omega]
  rw [hform]
  simp
  linear_combination (h.coeff 0) * h2
lemma q2_k1_count (h2 : (2:F)=0) (hq : Fintype.card F = 2)
    (hh : h.Monic) (hd : h.natDegree = 3) :
    (univ.filter (fun c : F => (agree h (C c)).card = 2)).card
      = if h.coeff 1 = (h.coeff 2)^2 then 0 else 1 := by
  have hmem : ∀ x : F, x = 0 ∨ x = 1 := by
    intro x; have := mem_univ x; rw [univ_eq_zero_one hq h2] at this; simpa using this
  have hsq : ∀ x : F, x^2 = x := by
    intro x; rcases hmem x with rfl | rfl <;> simp
  have heval := cubic_eval h2 hh hd
  have hiff : h.eval 0 = h.eval 1 ↔ h.coeff 1 ≠ (h.coeff 2)^2 := by
    rw [hsq]
    constructor
    · intro he hbad
      rw [← hbad] at heval
      have hsum : h.eval 1 + h.eval 0 = 1 := by
        linear_combination heval + (h.coeff 1) * h2
      rw [← he, add_self_char2 h2] at hsum
      exact zero_ne_one hsum
    · intro hne
      rcases hmem (h.coeff 2) with ha | ha <;> rcases hmem (h.coeff 1) with hb | hb <;>
        simp [ha, hb, h2] at hne heval ⊢ <;> linear_combination heval - (h.eval 1) * h2 + h2
  by_cases hbad : h.coeff 1 = (h.coeff 2)^2
  · rw [if_pos hbad]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c _
    intro hc
    have hsub : agree h (C c) ⊆ ({0, 1} : Finset F) := by
      rw [← univ_eq_zero_one hq h2]; exact subset_univ _
    have heq : agree h (C c) = {0, 1} := by
      apply eq_of_subset_of_card_le hsub
      rw [hc]
      have h01 : (0:F) ≠ 1 := by
        intro h01
        have h11 : (1:F) + 1 = 0 := by linear_combination h2
        rw [h01] at h11; simp at h11
      simp [h01]
    have h0 : (0:F) ∈ agree h (C c) := by rw [heq]; simp
    have h1 : (1:F) ∈ agree h (C c) := by rw [heq]; simp
    simp only [agree, mem_filter, mem_univ, true_and, eval_C] at h0 h1
    exact (hiff.mp (h0.symm.trans h1)) hbad
  · rw [if_neg hbad]
    have he : h.eval 0 = h.eval 1 := hiff.mpr hbad
    have hfilter : univ.filter (fun c : F => (agree h (C c)).card = 2)
        = {h.eval 0} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hc
        have hsub : agree h (C c) ⊆ ({0, 1} : Finset F) := by
          rw [← univ_eq_zero_one hq h2]; exact subset_univ _
        have heq : agree h (C c) = {0, 1} := by
          apply eq_of_subset_of_card_le hsub
          rw [hc]
          have h01 : (0:F) ≠ 1 := by
            intro h01
            have h11 : (1:F) + 1 = 0 := by linear_combination h2
            rw [h01] at h11; simp at h11
          simp [h01]
        have h0 : (0:F) ∈ agree h (C c) := by rw [heq]; simp
        simp only [agree, mem_filter, mem_univ, true_and, eval_C] at h0
        exact h0
      · intro rfl
        have heq : agree h (C (h.eval 0)) = {0, 1} := by
          ext x
          simp only [agree, mem_filter, mem_univ, true_and, eval_C, mem_insert,
            mem_singleton]
          rcases hmem x with rfl | rfl
          · simp
          · simp [he]
        rw [heq]
        have h01 : (0:F) ≠ 1 := by
          intro h01
          have h11 : (1:F) + 1 = 0 := by linear_combination h2
          rw [h01] at h11; simp at h11
        simp [h01]
    rw [hfilter, card_singleton]
lemma solve_pair {x y A B u v : ℂ} (huv : u ≠ v)
    (hsum : x + y = A) (hweighted : u * x + v * y = B) :
    x = (B - v * A) / (u - v) ∧ y = (u * A - B) / (u - v) := by
  constructor
  · field_simp; linear_combination hweighted - v * hsum
  · field_simp; linear_combination u * hsum - hweighted
lemma centre_coeffs (hk : 2 ≤ k) (α β : F) :
    (X^(k+1) + C α * X^k + C β * X^(k-1) : F[X]).coeff (k+1) = 1 ∧
    (X^(k+1) + C α * X^k + C β * X^(k-1) : F[X]).coeff k = α ∧
    (X^(k+1) + C α * X^k + C β * X^(k-1) : F[X]).coeff (k-1) = β := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X_pow] <;> omega
end GapTwoLocator
