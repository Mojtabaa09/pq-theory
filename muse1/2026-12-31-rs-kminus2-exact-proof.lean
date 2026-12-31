import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved
import ArkLib.Data.CodingTheory.ListDecodability
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

namespace RsKminus2Exact

open Polynomial

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
  {domain : ι ↪ F} {k : ℕ}

/-- The polynomial with coefficient vector `v`. -/
noncomputable def polyOf (v : Fin k → F) : F[X] := ∑ i, C (v i) * X ^ (i : ℕ)

/-- The Reed–Solomon codeword of the coefficient vector `v`. -/
noncomputable def wordOf (domain : ι ↪ F) (v : Fin k → F) : ι → F := fun i => eval (domain i) (polyOf v)

/-- The agreement set of the codeword of `v` with a centre `y`. -/
noncomputable def agreeSet (domain : ι ↪ F) (v : Fin k → F) (y : ι → F) : Finset ι :=
  Finset.univ.filter fun i => wordOf domain v i = y i

/-- The number of agreements of the codeword of `v` with a centre `y`. -/
noncomputable def agree (domain : ι ↪ F) (v : Fin k → F) (y : ι → F) : ℕ := (agreeSet domain v y).card

omit [Fintype F] [DecidableEq F] in
lemma coeff_polyOf (v : Fin k → F) (m : ℕ) :
    (polyOf v).coeff m = if h : m < k then v ⟨m, h⟩ else 0 := by
  by_cases h : m < k
  · rw [dite_eq_left h]
    simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    have hsingle : (∑ x : Fin k, if m = (x : ℕ) then v x else 0)
        = if m = ((⟨m, h⟩ : Fin k) : ℕ) then v ⟨m, h⟩ else 0 := by
      apply Fintype.sum_eq_single
      intro x hx
      have hmx : ¬ m = (x : ℕ) := fun hmx => hx (Fin.ext hmx.symm)
      simp [hmx]
    rw [hsingle]
    simp
  · rw [dite_eq_right h]
    simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    apply Finset.sum_eq_zero
    intro i _
    have hmi : ¬ m = (i : ℕ) := fun hmi => h (hmi ▸ i.is_lt)
    simp [hmi]

omit [Fintype F] [DecidableEq F] in
lemma natDegree_polyOf_le (_hk : 1 ≤ k) (v : Fin k → F) :
    natDegree (polyOf v) ≤ k - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Nat.le_pred_of_lt i.is_lt)

omit [Fintype F] [DecidableEq F] in
lemma degree_polyOf_lt (hk : 1 ≤ k) (v : Fin k → F) :
    degree (polyOf v) < k := by
  refine (Polynomial.degree_le_natDegree).trans_lt ?_
  have h := natDegree_polyOf_le hk v
  have : ((k - 1 : ℕ) : WithBot ℕ) < k := by
    exact_mod_cast Nat.sub_lt hk one_pos
  have h2 : ((natDegree (polyOf v) : ℕ) : WithBot ℕ) ≤ ((k - 1 : ℕ) : WithBot ℕ) := by
    exact_mod_cast h
  exact h2.trans_lt this

omit [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] in
lemma wordOf_mem_code (hk : 1 ≤ k) (v : Fin k → F) :
    wordOf domain v ∈ ReedSolomon.code domain k :=
  ReedSolomon.mem_code_iff_eval.mpr ⟨polyOf v, degree_polyOf_lt hk v, fun _ => rfl⟩

omit [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] in
lemma exists_wordOf_of_mem_code {c : ι → F} (hc : c ∈ ReedSolomon.code domain k) :
    ∃ v : Fin k → F, wordOf domain v = c := by
  obtain ⟨p, hp, hev⟩ := ReedSolomon.mem_code_iff_eval.mp hc
  refine ⟨fun i => p.coeff i, ?_⟩
  have hpoly : polyOf (fun i : Fin k => p.coeff i) = p := by
    ext m
    rw [coeff_polyOf]
    by_cases h : m < k
    · simp [h]
    · simp only [dite_eq_right h]
      exact (Polynomial.coeff_eq_zero_of_degree_lt
        (hp.trans_le (by exact_mod_cast Nat.le_of_not_lt h))).symm
  funext i
  show eval (domain i) (polyOf _) = c i
  rw [hpoly]
  exact hev i

omit [DecidableEq ι] [Fintype F] in
/-- A nonzero polynomial has at most `natDegree` roots on the domain. -/
lemma card_filter_eval_eq_zero_le {p : F[X]} (hp : p ≠ 0) :
    (Finset.univ.filter fun i => eval (domain i) p = 0).card ≤ natDegree p := by
  calc (Finset.univ.filter fun i => eval (domain i) p = 0).card
      = ((Finset.univ.filter fun i => eval (domain i) p = 0).image domain).card :=
        (Finset.card_image_of_injective _ domain.injective).symm
    _ ≤ p.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact (Finset.mem_filter.mp hi).2
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ natDegree p := Polynomial.card_roots' p

omit [DecidableEq ι] [Fintype F] in
lemma wordOf_injective (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    Function.Injective (wordOf domain (k := k)) := by
  intro v w hvw
  have hpoly : polyOf v = polyOf w := by
    by_contra hne
    have hp : polyOf v - polyOf w ≠ 0 := sub_ne_zero.mpr hne
    have hfilter : (Finset.univ.filter fun i => eval (domain i) (polyOf v - polyOf w) = 0)
        = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      rw [eval_sub, sub_eq_zero]
      exact congr_fun hvw i
    have hle := card_filter_eval_eq_zero_le (domain := domain) hp
    rw [hfilter, Finset.card_univ] at hle
    have hdeg : natDegree (polyOf v - polyOf w) ≤ k - 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (natDegree_polyOf_le hk v) (natDegree_polyOf_le hk w))
    omega
  funext i
  have := congrArg (fun p => p.coeff (i : ℕ)) hpoly
  rwa [coeff_polyOf, coeff_polyOf, dite_eq_left i.is_lt, dite_eq_left i.is_lt] at this

omit [DecidableEq ι] [Fintype F] in
/-- Against the deep-hole centre `x ↦ x^k`, agreement is at most `k`. -/
lemma agree_centre_le (hk : 1 ≤ k) (v : Fin k → F) :
    agree domain v (fun i => (domain i) ^ k) ≤ k := by
  have hcoeff : (X ^ k - polyOf v).coeff k = 1 := by
    rw [coeff_sub, Polynomial.coeff_X_pow_self, coeff_polyOf, dite_eq_right (lt_irrefl k),
      sub_zero]
  have hp : (X ^ k - polyOf v : F[X]) ≠ 0 := fun h => by
    rw [h] at hcoeff
    simp at hcoeff
  have hnat : natDegree (X ^ k - polyOf v : F[X]) = k := by
    apply le_antisymm _ (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_X_pow_le k
    · exact (natDegree_polyOf_le hk v).trans (Nat.sub_le k 1)
  have hfilter : agreeSet domain v (fun i => (domain i) ^ k)
      = Finset.univ.filter fun i => eval (domain i) (X ^ k - polyOf v) = 0 := by
    ext i
    unfold agreeSet wordOf
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_pow, eval_X]
    constructor
    · intro h
      rw [h, sub_self]
    · intro h
      exact (eq_of_sub_eq_zero h).symm
  unfold agree
  rw [hfilter]
  have hle := card_filter_eval_eq_zero_le (domain := domain) hp
  rwa [hnat] at hle

omit [Fintype F] [DecidableEq F] in
lemma polyOf_add (v w : Fin k → F) : polyOf (v + w) = polyOf v + polyOf w := by
  simp [polyOf, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] in
lemma wordOf_add (v w : Fin k → F) : wordOf domain (v + w) = wordOf domain v + wordOf domain w := by
  funext i
  simp [wordOf, polyOf_add]

/-- The evaluation fibre over a set `T` of `j ≤ k` coordinates has `q^(k-j)`
elements. -/
lemma card_fiber (T : Finset ι) {j : ℕ} (hT : T.card = j) (hjk : j ≤ k)
    (y : ι → F) :
    (Finset.univ.filter fun v : Fin k → F => ∀ i ∈ T, wordOf domain v i = y i).card
      = Fintype.card F ^ (k - j) := by
  set E : (Fin k → F) → (T → F) := fun v i => wordOf domain v i.1 with hE
  have hfilter : (Finset.univ.filter fun v : Fin k → F => ∀ i ∈ T, wordOf domain v i = y i)
      = Finset.univ.filter fun v => E v = fun i : T => y i.1 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hE]
    constructor
    · intro h
      funext i
      exact h i.1 i.2
    · intro h i hi
      exact congr_fun h ⟨i, hi⟩
  rw [hfilter]
  have hEadd : ∀ v w, E (v + w) = E v + E w := by
    intro v w
    funext i
    show wordOf domain (v + w) i.1 = wordOf domain v i.1 + wordOf domain w i.1
    have := congr_fun (wordOf_add (domain := domain) v w) i.1
    simpa [Pi.add_apply] using this
  have hsurj : Function.Surjective E := by
    intro w
    classical
    set p := Lagrange.interpolate Finset.univ (fun i : T => domain i.1) w with hp
    have hinj : Set.InjOn (fun i : T => domain i.1) ((Finset.univ : Finset T) : Set T) := by
      intro a _ b _ hab
      exact Subtype.ext (domain.injective hab)
    have hdeg : degree p < k := by
      have h1 : degree p < (Finset.univ.card : WithBot ℕ) :=
        Lagrange.degree_interpolate_lt w hinj
      rw [Finset.card_univ, Fintype.card_coe, hT] at h1
      exact h1.trans_le (by exact_mod_cast hjk)
    refine ⟨fun i => p.coeff i, ?_⟩
    have hpoly : polyOf (fun i : Fin k => p.coeff i) = p := by
      ext m
      rw [coeff_polyOf]
      by_cases h : m < k
      · simp [h]
      · simp only [dite_eq_right h]
        exact (Polynomial.coeff_eq_zero_of_degree_lt
          (hdeg.trans_le (by exact_mod_cast Nat.le_of_not_lt h))).symm
    funext i
    show wordOf domain (fun i : Fin k => p.coeff i) i.1 = w i
    show eval (domain i.1) (polyOf _) = w i
    rw [hpoly]
    exact Lagrange.eval_interpolate_at_node w hinj (Finset.mem_univ i)
  have hfiber : ∀ w w' : T → F,
      (Finset.univ.filter fun v => E v = w).card
        = (Finset.univ.filter fun v => E v = w').card := by
    intro w w'
    obtain ⟨v0, hv0⟩ := hsurj (w' - w)
    apply Finset.card_bij' (fun v _ => v + v0) (fun v _ => v - v0)
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hEadd, hv.2, hv0, add_comm w (w' - w), sub_add_cancel]
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : E (v - v0) + E v0 = w' := by
        rw [← hEadd, sub_add_cancel]
        exact hv.2
      rw [hv0] at h1
      have h2 : E (v - v0) = w' - (w' - w) := by
        rw [eq_sub_iff_add_eq]
        exact h1
      rwa [sub_sub_cancel] at h2
    · intro v _
      simp
    · intro v _
      simp
  have hsum : ∑ w : T → F, (Finset.univ.filter fun v => E v = w).card
      = Fintype.card F ^ k := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := E)
      (fun v _ => Finset.mem_univ (E v))]
    simp
  have hconst : ∑ w : T → F, (Finset.univ.filter fun v => E v = w).card
      = Fintype.card F ^ j
        * (Finset.univ.filter fun v => E v = fun i : T => y i.1).card := by
    rw [Finset.sum_congr rfl (fun w _ => hfiber w (fun i : T => y i.1))]
    rw [Finset.sum_const, Finset.card_univ]
    simp [hT]
  have hq : 0 < Fintype.card F ^ j :=
    Nat.pow_pos Fintype.card_pos
  have heq : Fintype.card F ^ j
        * (Finset.univ.filter fun v => E v = fun i : T => y i.1).card
      = Fintype.card F ^ j * Fintype.card F ^ (k - j) := by
    rw [← hconst, hsum, ← pow_add, Nat.add_sub_cancel' hjk]
  exact Nat.eq_of_mul_eq_mul_left hq heq

/-- The `j`-th agreement moment over all coefficient vectors. -/
lemma moment {j : ℕ} (hjk : j ≤ k) (y : ι → F) :
    ∑ v : Fin k → F, (agree domain v y).choose j
      = (Fintype.card ι).choose j * Fintype.card F ^ (k - j) := by
  have step1 : ∀ v : Fin k → F, (agree domain v y).choose j
      = ∑ T ∈ Finset.powersetCard j Finset.univ,
          (if T ⊆ agreeSet domain v y then 1 else 0) := by
    intro v
    have hset : Finset.powersetCard j (agreeSet domain v y)
        = (Finset.powersetCard j Finset.univ).filter (· ⊆ agreeSet domain v y) := by
      ext T
      simp [Finset.mem_powersetCard, and_comm]
    unfold agree
    rw [← Finset.card_powersetCard, hset, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun v _ => step1 v), Finset.sum_comm]
  have step2 : ∀ T ∈ Finset.powersetCard j Finset.univ,
      (∑ v : Fin k → F, (if T ⊆ agreeSet domain v y then 1 else 0))
        = Fintype.card F ^ (k - j) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [← Finset.card_filter]
    have hfilter : (Finset.univ.filter fun v : Fin k → F => T ⊆ agreeSet domain v y)
        = Finset.univ.filter fun v : Fin k → F => ∀ i ∈ T, wordOf domain v i = y i := by
      ext v
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro h i hi
        have hi' : i ∈ agreeSet domain v y := h hi
        unfold agreeSet at hi'
        rw [Finset.mem_filter] at hi'
        exact hi'.2
      · intro h i hi
        unfold agreeSet
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ i, h i hi⟩
    rw [hfilter]
    exact card_fiber (domain := domain) T hT.2 hjk y
  rw [Finset.sum_congr rfl step2, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

/-- Binomial absorption, in `ℕ`. -/
lemma absorb_nat (a s : ℕ) : (s + 1) * a.choose (s + 1) = (a - s) * a.choose s := by
  by_cases h : s < a
  · have h1 := Nat.choose_mul (n := a) (k := s + 1) (s := 1) (by omega)
    rw [Nat.choose_one_right, Nat.choose_one_right] at h1
    have h2 := Nat.choose_mul_succ_eq (a - 1) s
    rw [show a - 1 + 1 = a by omega] at h2
    calc (s + 1) * a.choose (s + 1) = a.choose (s + 1) * (s + 1) := mul_comm _ _
      _ = a * (a - 1).choose s := h1
      _ = (a - 1).choose s * a := mul_comm _ _
      _ = a.choose s * (a - s) := h2
      _ = (a - s) * a.choose s := mul_comm _ _
  · rw [Nat.choose_eq_zero_of_lt (by omega : a < s + 1),
      Nat.sub_eq_zero_of_le (by omega : a ≤ s)]
    simp

/-- The dual certificate `f_r(a) = C(a,r) - r·C(a,r+1) + C(r+1,2)·C(a,r+2)`. -/
def fval (r a : ℕ) : ℤ :=
  (a.choose r : ℤ) - r * (a.choose (r + 1) : ℤ)
    + ((r + 1).choose 2 : ℤ) * (a.choose (r + 2) : ℤ)

lemma fval_eq_zero_of_lt {r a : ℕ} (h : a < r) : fval r a = 0 := by
  unfold fval
  rw [Nat.choose_eq_zero_of_lt h,
    Nat.choose_eq_zero_of_lt (show a < r + 1 by omega),
    Nat.choose_eq_zero_of_lt (show a < r + 2 by omega)]
  simp

lemma fval_self (r : ℕ) : fval r r = 1 := by
  unfold fval
  rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (show r < r + 1 by omega),
    Nat.choose_eq_zero_of_lt (show r < r + 2 by omega)]
  simp

/-- The forward difference of the certificate, for `r ≥ 1` and `a ≥ r`. -/
lemma fval_diff {r a : ℕ} (hr : 1 ≤ r) (ha : r ≤ a) :
    2 * (fval r (a + 1) - fval r a)
      = ((a - r : ℕ) : ℤ) * (((a - r : ℕ) : ℤ) - 1) * (a.choose (r - 1) : ℤ) := by
  have hpascal : ∀ s : ℕ, 1 ≤ s →
      ((a + 1).choose s : ℤ) = (a.choose s : ℤ) + (a.choose (s - 1) : ℤ) := by
    intro s hs
    obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  have h1 : (r : ℤ) * (a.choose r : ℤ)
      = (((a - r : ℕ) : ℤ) + 1) * (a.choose (r - 1) : ℤ) := by
    have h := absorb_nat a (r - 1)
    rw [Nat.sub_add_cancel hr] at h
    have hcast : ((r : ℤ)) * (a.choose r : ℤ)
        = ((a - (r - 1) : ℕ) : ℤ) * (a.choose (r - 1) : ℤ) := by
      exact_mod_cast h
    rw [hcast]
    congr 1
    have : a - (r - 1) = (a - r) + 1 := by omega
    rw [this]
    push_cast
    ring
  have h2 : ((r : ℤ) + 1) * (a.choose (r + 1) : ℤ)
      = ((a - r : ℕ) : ℤ) * (a.choose r : ℤ) := by
    have h := absorb_nat a r
    have hcast : (((r + 1 : ℕ) : ℤ)) * (a.choose (r + 1) : ℤ)
        = ((a - r : ℕ) : ℤ) * (a.choose r : ℤ) := by
      exact_mod_cast h
    rw [← hcast]
    push_cast
    ring
  have h3 : 2 * ((r + 1).choose 2 : ℤ) = r * (r + 1) := by
    have h := absorb_nat (r + 1) 1
    rw [Nat.choose_one_right] at h
    have hcast : (2 : ℤ) * ((r + 1).choose 2 : ℤ)
        = (((r + 1 - 1 : ℕ)) : ℤ) * ((r + 1 : ℕ) : ℤ) := by
      exact_mod_cast h
    rw [hcast]
    push_cast
    ring
  unfold fval
  rw [hpascal r hr, hpascal (r + 1) (by omega), hpascal (r + 2) (by omega)]
  have e1 : (r + 1 - 1) = r := by omega
  have e2 : (r + 2 - 1) = r + 1 := by omega
  rw [e1, e2]
  linear_combination
    (((a - r : ℕ) : ℤ) - 2) * h1 + (r : ℤ) * h2 + (a.choose (r + 1) : ℤ) * h3

lemma one_le_fval {r : ℕ} (hr : 1 ≤ r) (m : ℕ) : 1 ≤ fval r (r + m) := by
  induction m with
  | zero => simpa using le_of_eq (fval_self r).symm
  | succ m ih =>
    have hdiff := fval_diff hr (a := r + m) (by omega)
    rw [Nat.add_sub_cancel_left] at hdiff
    have hnonneg : 0 ≤ (m : ℤ) * ((m : ℤ) - 1) * ((r + m).choose (r - 1) : ℤ) := by
      apply mul_nonneg _ (by positivity)
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have : (1 : ℤ) ≤ m := by exact_mod_cast hm
        nlinarith
    rw [show r + (m + 1) = r + m + 1 by omega]
    linarith

lemma fval_nonneg {r a : ℕ} (hr : 1 ≤ r) : 0 ≤ fval r a := by
  rcases lt_or_ge a r with h | h
  · rw [fval_eq_zero_of_lt h]
  · have := one_le_fval hr (a - r)
    rw [Nat.add_sub_cancel' h] at this
    linarith

lemma fval_eq_one_of_le {r a : ℕ} (hr : 1 ≤ r) (h1 : r ≤ a) (h2 : a ≤ r + 2) :
    fval r a = 1 := by
  have hdiff0 : fval r (r + 1) = 1 := by
    have h := fval_diff hr (a := r) (le_refl r)
    rw [Nat.sub_self] at h
    simp only [Nat.cast_zero, zero_mul] at h
    rw [fval_self] at h
    linarith
  have hdiff1 : fval r (r + 2) = 1 := by
    have h := fval_diff hr (a := r + 1) (by omega)
    have e : r + 1 - r = 1 := by omega
    rw [e] at h
    simp only [Nat.cast_one, sub_self, mul_zero, zero_mul] at h
    have e2 : r + 1 + 1 = r + 2 := by omega
    rw [e2, hdiff0] at h
    linarith
  have : a = r ∨ a = r + 1 ∨ a = r + 2 := by omega
  rcases this with h | h | h <;> rw [h]
  · exact fval_self r
  · exact hdiff0
  · exact hdiff1

/-- The sum of the certificate over all coefficient vectors is the moment
combination. -/
lemma sum_fval (hk : 3 ≤ k) (y : ι → F) :
    ∑ v : Fin k → F, fval (k - 2) (agree domain v y)
      = ((Fintype.card ι).choose (k - 2) : ℤ) * (Fintype.card F : ℤ) ^ 2
        - ((k - 2 : ℕ) : ℤ) * ((Fintype.card ι).choose (k - 1) : ℤ)
            * (Fintype.card F : ℤ)
        + (((k - 1).choose 2 : ℕ) : ℤ) * ((Fintype.card ι).choose k : ℤ) := by
  have hmoment : ∀ j : ℕ, j ≤ k →
      ∑ v : Fin k → F, ((agree domain v y).choose j : ℤ)
        = ((Fintype.card ι).choose j : ℤ)
            * (Fintype.card F : ℤ) ^ (k - j) := by
    intro j hjk
    have h := moment (domain := domain) hjk y
    have hcast : ((∑ v : Fin k → F, (agree domain v y).choose j : ℕ) : ℤ)
        = (((Fintype.card ι).choose j
            * Fintype.card F ^ (k - j) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hcast
    exact hcast
  have hfval : ∀ v : Fin k → F, fval (k - 2) (agree domain v y)
      = ((agree domain v y).choose (k - 2) : ℤ)
        - ((k - 2 : ℕ) : ℤ) * ((agree domain v y).choose (k - 1) : ℤ)
        + (((k - 1).choose 2 : ℕ) : ℤ) * ((agree domain v y).choose k : ℤ) := by
    intro v
    unfold fval
    rw [show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega]
  rw [Finset.sum_congr rfl (fun v _ => hfval v), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hmoment (k - 2) (by omega), hmoment (k - 1) (by omega), hmoment k (le_refl k)]
  have e1 : k - (k - 2) = 2 := by omega
  have e2 : k - (k - 1) = 1 := by omega
  rw [e1, e2, Nat.sub_self, pow_one, pow_zero, mul_one]
  ring

/-- The doubled closed formula, as a natural number. -/
def formulaNat (n q k : ℕ) : ℕ :=
  2 * n.choose k + 2 * n.choose (k - 1) * (q - n + k - 1)
    + n.choose (k - 2) * ((q ^ 2 - q) + (q - n + k - 2) * (q - n + k - 1))

lemma formulaNat_even (hk : 3 ≤ k) {n q : ℕ} (hnq : n ≤ q) :
    Even (formulaNat n q k) := by
  unfold formulaNat
  apply Even.add
  · apply Even.add
    · exact ⟨n.choose k, two_mul _⟩
    · exact ⟨n.choose (k - 1) * (q - n + k - 1), by ring⟩
  · apply Even.mul_left
    apply Even.add
    · have h : q ^ 2 - q = q * (q - 1) := by
        rw [pow_two, Nat.mul_sub, mul_one]
      rw [h]
      exact Nat.even_mul_pred_self q
    · have h : q - n + k - 1 = (q - n + k - 2) + 1 := by omega
      rw [h]
      exact Nat.even_mul_succ_self _

/-- The doubled formula equals twice the moment combination. -/
lemma formulaNat_cast (hk : 3 ≤ k) {n q : ℕ} (hkn : k ≤ n) (hnq : n ≤ q) :
    (formulaNat n q k : ℤ)
      = 2 * (((n.choose (k - 2) : ℕ) : ℤ) * (q : ℤ) ^ 2
        - ((k - 2 : ℕ) : ℤ) * ((n.choose (k - 1) : ℕ) : ℤ) * (q : ℤ)
        + (((k - 1).choose 2 : ℕ) : ℤ) * ((n.choose k : ℕ) : ℤ)) := by
  have hR1 : ((k : ℤ) - 1) * ((n.choose (k - 1) : ℕ) : ℤ)
      = ((n : ℤ) - k + 2) * ((n.choose (k - 2) : ℕ) : ℤ) := by
    have h := absorb_nat n (k - 2)
    rw [show k - 2 + 1 = k - 1 by omega, show n - (k - 2) = n - k + 2 by omega] at h
    have hcast : (((k - 1 : ℕ)) : ℤ) * ((n.choose (k - 1) : ℕ) : ℤ)
        = (((n - k + 2 : ℕ)) : ℤ) * ((n.choose (k - 2) : ℕ) : ℤ) := by
      exact_mod_cast h
    have e1 : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      simp
    have e2 : (((n - k + 2 : ℕ)) : ℤ) = (n : ℤ) - k + 2 := by
      rw [show n - k + 2 = (n - k) + 2 by omega, Nat.cast_add,
        Nat.cast_sub hkn]
      push_cast
      ring
    rw [← e1, ← e2]
    exact hcast
  have hR2 : (k : ℤ) * ((n.choose k : ℕ) : ℤ)
      = ((n : ℤ) - k + 1) * ((n.choose (k - 1) : ℕ) : ℤ) := by
    have h := absorb_nat n (k - 1)
    rw [show k - 1 + 1 = k by omega, show n - (k - 1) = n - k + 1 by omega] at h
    have hcast : ((k : ℕ) : ℤ) * ((n.choose k : ℕ) : ℤ)
        = (((n - k + 1 : ℕ)) : ℤ) * ((n.choose (k - 1) : ℕ) : ℤ) := by
      exact_mod_cast h
    have e2 : (((n - k + 1 : ℕ)) : ℤ) = (n : ℤ) - k + 1 := by
      rw [show n - k + 1 = (n - k) + 1 by omega, Nat.cast_add,
        Nat.cast_sub hkn]
      push_cast
      ring
    rw [← e2]
    exact hcast
  have e1 : (((q - n + k - 1 : ℕ)) : ℤ) = (q : ℤ) - n + k - 1 := by
    rw [show q - n + k - 1 = (q - n) + (k - 1) by omega, Nat.cast_add,
      Nat.cast_sub hnq, Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    ring
  have e2 : (((q - n + k - 2 : ℕ)) : ℤ) = (q : ℤ) - n + k - 2 := by
    rw [show q - n + k - 2 = (q - n) + (k - 2) by omega, Nat.cast_add,
      Nat.cast_sub hnq, Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast
    ring
  have e3 : (((q ^ 2 - q : ℕ)) : ℤ) = (q : ℤ) ^ 2 - q := by
    rw [Nat.cast_sub (by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp
      · calc q = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ 2 := Nat.pow_le_pow_right hq (by omega))]
    push_cast
    ring
  have e4 : (((k - 2 : ℕ)) : ℤ) = (k : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast
    ring
  have hcast2 : 2 * (((k - 1).choose 2 : ℕ) : ℤ)
      = ((k : ℤ) - 2) * ((k : ℤ) - 1) := by
    have h := absorb_nat (k - 1) 1
    rw [Nat.choose_one_right, show k - 1 - 1 = k - 2 by omega] at h
    have hcast : (2 : ℤ) * (((k - 1).choose 2 : ℕ) : ℤ)
        = (((k - 2 : ℕ)) : ℤ) * (((k - 1 : ℕ)) : ℤ) := by
      exact_mod_cast h
    rw [e4] at hcast
    have e6 : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      simp
    rw [e6] at hcast
    exact hcast
  unfold formulaNat
  push_cast
  rw [e1, e2, e3, e4]
  linear_combination
    (2 * (q : ℤ) - ((n : ℤ) - k) - 1) * hR1 - ((k : ℤ) - 3) * hR2
      - ((n.choose k : ℕ) : ℤ) * hcast2

omit [DecidableEq ι] [Fintype F] in
/-- Membership in the point list at radius `(n-k+2)/n` is agreement `≥ k-2`. -/
lemma mem_close_iff (hk : 3 ≤ k) (hkn : k ≤ Fintype.card ι) {y c : ι → F} :
    c ∈ Code.closeCodewordsRel
        ((ReedSolomon.code domain k : Submodule F (ι → F)) : Set (ι → F)) y
        (((Fintype.card ι - k + 2 : ℕ) : ℝ) / Fintype.card ι)
      ↔ ∃ v : Fin k → F, wordOf domain v = c ∧ k - 2 ≤ agree domain v y := by
  have hn : (0 : ℝ) < Fintype.card ι := by
    have : 0 < Fintype.card ι := by omega
    exact_mod_cast this
  have hham : ∀ v : Fin k → F,
      hammingDist y (wordOf domain v) + agree domain v y = Fintype.card ι := by
    intro v
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun i => wordOf domain v i = y i)
    rw [Finset.card_univ] at h
    have hneg : (Finset.univ.filter fun i => ¬ wordOf domain v i = y i)
        = Finset.univ.filter fun i => y i ≠ wordOf domain v i := by
      ext i
      simp [eq_comm]
    rw [hneg] at h
    unfold agree agreeSet
    rw [add_comm]
    exact h
  rw [Code.mem_closeCodewordsRel_iff]
  constructor
  · rintro ⟨hc, hd⟩
    obtain ⟨v, hv⟩ := exists_wordOf_of_mem_code (domain := domain) hc
    refine ⟨v, hv, ?_⟩
    rw [Code.relHammingDist_coe, ← hv] at hd
    have hle : hammingDist y (wordOf domain v) ≤ Fintype.card ι - k + 2 := by
      have h2 := mul_le_mul_of_nonneg_right hd hn.le
      rw [div_mul_cancel₀ _ (ne_of_gt hn), div_mul_cancel₀ _ (ne_of_gt hn)] at h2
      exact_mod_cast h2
    have := hham v
    omega
  · rintro ⟨v, rfl, hag⟩
    refine ⟨wordOf_mem_code (domain := domain) (by omega) v, ?_⟩
    rw [Code.relHammingDist_coe]
    have hle : hammingDist y (wordOf domain v) ≤ Fintype.card ι - k + 2 := by
      have := hham v
      omega
    gcongr

/-- The exact list size of the Reed–Solomon code at agreement `k-2`
(radius `(n-k+2)/n`), for `3 ≤ k ≤ n`: the doubled formula
`2·C(n,k) + 2·C(n,k-1)(q-n+k-1) + C(n,k-2)[q²-q + (q-n+k-2)(q-n+k-1)]`,
with the geometric `q-n` term, divided by two. The upper bound is the
three-moment certificate generalising the agreement-`k-1` record; attainment
is at the deep-hole centre `x ↦ x^k`, where agreement is at most `k`. -/
theorem result (hk : 3 ≤ k) (hkn : k ≤ Fintype.card ι) :
    Code.Lambda
        ((ReedSolomon.code domain k : Submodule F (ι → F)) : Set (ι → F))
        (((Fintype.card ι - k + 2 : ℕ) : ℝ) / Fintype.card ι)
      = (((2 * (Fintype.card ι).choose k
          + 2 * (Fintype.card ι).choose (k - 1)
              * (Fintype.card F - Fintype.card ι + k - 1)
          + (Fintype.card ι).choose (k - 2)
              * (((Fintype.card F) ^ 2 - Fintype.card F)
                + (Fintype.card F - Fintype.card ι + k - 2)
                  * (Fintype.card F - Fintype.card ι + k - 1))) / 2 : ℕ) : ℕ∞) := by
  have hnq : Fintype.card ι ≤ Fintype.card F :=
    Fintype.card_le_of_injective domain domain.injective
  have hDcast : ((formulaNat (Fintype.card ι) (Fintype.card F) k / 2 : ℕ) : ℤ)
      = ((Fintype.card ι).choose (k - 2) : ℤ) * (Fintype.card F : ℤ) ^ 2
        - ((k - 2 : ℕ) : ℤ) * ((Fintype.card ι).choose (k - 1) : ℤ)
            * (Fintype.card F : ℤ)
        + (((k - 1).choose 2 : ℕ) : ℤ) * ((Fintype.card ι).choose k : ℤ) := by
    have heven := formulaNat_even hk hnq
    obtain ⟨d, hd⟩ := heven
    have h2 : 2 * (formulaNat (Fintype.card ι) (Fintype.card F) k / 2)
        = formulaNat (Fintype.card ι) (Fintype.card F) k := by omega
    have hcast : (2 : ℤ)
          * ((formulaNat (Fintype.card ι) (Fintype.card F) k / 2 : ℕ) : ℤ)
        = (formulaNat (Fintype.card ι) (Fintype.card F) k : ℤ) := by
      exact_mod_cast h2
    rw [formulaNat_cast hk hkn hnq] at hcast
    linarith
  have hupper : ∀ y : ι → F,
      (Code.closeCodewordsRel
        ((ReedSolomon.code domain k : Submodule F (ι → F)) : Set (ι → F)) y
        (((Fintype.card ι - k + 2 : ℕ) : ℝ) / Fintype.card ι)).encard
        ≤ ((formulaNat (Fintype.card ι) (Fintype.card F) k / 2 : ℕ) : ℕ∞) := by
    intro y
    have hsub : Code.closeCodewordsRel
          ((ReedSolomon.code domain k : Submodule F (ι → F)) : Set (ι → F)) y
          (((Fintype.card ι - k + 2 : ℕ) : ℝ) / Fintype.card ι)
        ⊆ wordOf (k := k) domain ''
          ↑(Finset.univ.filter fun v : Fin k → F => k - 2 ≤ agree domain v y) := by
      intro c hc
      obtain ⟨v, hv, hag⟩ := (mem_close_iff (domain := domain) hk hkn).mp hc
      exact ⟨v, Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hag⟩), hv⟩
    have hcard : (Finset.univ.filter
          fun v : Fin k → F => k - 2 ≤ agree domain v y).card
        ≤ formulaNat (Fintype.card ι) (Fintype.card F) k / 2 := by
      have hle : ((Finset.univ.filter
            fun v : Fin k → F => k - 2 ≤ agree domain v y).card : ℤ)
          ≤ ((formulaNat (Fintype.card ι) (Fintype.card F) k / 2 : ℕ) : ℤ) := by
        rw [hDcast, ← sum_fval (domain := domain) hk y]
        calc ((Finset.univ.filter
                fun v : Fin k → F => k - 2 ≤ agree domain v y).card : ℤ)
            = ∑ v ∈ Finset.univ.filter
                (fun v : Fin k → F => k - 2 ≤ agree domain v y), (1 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ v ∈ Finset.univ.filter
                (fun v : Fin k → F => k - 2 ≤ agree domain v y),
                fval (k - 2) (agree domain v y) := by
              apply Finset.sum_le_sum
              intro v hv
              rw [Finset.mem_filter] at hv
              have h := one_le_fval (r := k - 2) (by omega)
                (agree domain v y - (k - 2))
              rwa [Nat.add_sub_cancel' hv.2] at h
          _ ≤ ∑ v : Fin k → F, fval (k - 2) (agree domain v y) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _)
              intro v _ _
              exact fval_nonneg (by omega)
      exact_mod_cast hle
    calc (Code.closeCodewordsRel
            ((ReedSolomon.code domain k : Submodule F (ι → F)) : Set (ι → F)) y
            (((Fintype.card ι - k + 2 : ℕ) : ℝ) / Fintype.card ι)).encard
        ≤ (wordOf (k := k) domain ''
            ↑(Finset.univ.filter
              fun v : Fin k → F => k - 2 ≤ agree domain v y)).encard :=
          Set.encard_mono hsub
      _ ≤ (((Finset.univ.filter
            fun v : Fin k → F => k - 2 ≤ agree domain v y) : Finset (Fin k → F))
            : Set (Fin k → F)).encard :=
          Set.encard_image_le _ _
      _ = ((Finset.univ.filter
            fun v : Fin k → F => k - 2 ≤ agree domain v y).card : ℕ∞) :=
          Set.encard_coe_eq_coe_finsetCard _
      _ ≤ ((formulaNat (Fintype.card ι) (Fintype.card F) k / 2 : ℕ) : ℕ∞) := by
          exact_mod_cast hcard
  have hlower : ((formulaNat (Fintype.card ι) (Fintype.card F) k / 2 : ℕ) : ℕ∞)
      ≤ Code.Lambda
          ((ReedSolomon.code domain k : Submodule F (ι → F)) : Set (ι → F))
          (((Fintype.card ι - k + 2 : ℕ) : ℝ) / Fintype.card ι) := by
    set y0 : ι → F := fun i => (domain i) ^ k with hy0
    have hsub : wordOf (k := k) domain ''
          ↑(Finset.univ.filter fun v : Fin k → F => k - 2 ≤ agree domain v y0)
        ⊆ Code.closeCodewordsRel
          ((ReedSolomon.code domain k : Submodule F (ι → F)) : Set (ι → F)) y0
          (((Fintype.card ι - k + 2 : ℕ) : ℝ) / Fintype.card ι) := by
      rintro c ⟨v, hv, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      exact (mem_close_iff (domain := domain) hk hkn).mpr ⟨v, rfl, hv.2⟩
    have hcard : (Finset.univ.filter
          fun v : Fin k → F => k - 2 ≤ agree domain v y0).card
        = formulaNat (Fintype.card ι) (Fintype.card F) k / 2 := by
      have heq : ((Finset.univ.filter
            fun v : Fin k → F => k - 2 ≤ agree domain v y0).card : ℤ)
          = ((formulaNat (Fintype.card ι) (Fintype.card F) k / 2 : ℕ) : ℤ) := by
        rw [hDcast, ← sum_fval (domain := domain) hk y0]
        calc ((Finset.univ.filter
                fun v : Fin k → F => k - 2 ≤ agree domain v y0).card : ℤ)
            = ∑ v ∈ Finset.univ.filter
                (fun v : Fin k → F => k - 2 ≤ agree domain v y0), (1 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ∑ v ∈ Finset.univ.filter
                (fun v : Fin k → F => k - 2 ≤ agree domain v y0),
                fval (k - 2) (agree domain v y0) := by
              apply Finset.sum_congr rfl
              intro v hv
              rw [Finset.mem_filter] at hv
              have hle : agree domain v y0 ≤ (k - 2) + 2 := by
                have h := agree_centre_le (domain := domain) (by omega) v
                rw [← hy0] at h
                omega
              exact (fval_eq_one_of_le (by omega) hv.2 hle).symm
          _ = ∑ v : Fin k → F, fval (k - 2) (agree domain v y0) := by
              apply Finset.sum_subset (Finset.subset_univ _)
              intro v _ hv
              have hlt : ¬ k - 2 ≤ agree domain v y0 := fun hag =>
                hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hag⟩)
              exact fval_eq_zero_of_lt (by omega)
      exact_mod_cast heq
    calc ((formulaNat (Fintype.card ι) (Fintype.card F) k / 2 : ℕ) : ℕ∞)
        = (wordOf (k := k) domain ''
            ↑(Finset.univ.filter
              fun v : Fin k → F => k - 2 ≤ agree domain v y0)).encard := by
          rw [(wordOf_injective (domain := domain) (by omega) hkn).encard_image,
            Set.encard_coe_eq_coe_finsetCard, hcard]
      _ ≤ Code.Lambda
            ((ReedSolomon.code domain k : Submodule F (ι → F)) : Set (ι → F))
            (((Fintype.card ι - k + 2 : ℕ) : ℝ) / Fintype.card ι) :=
          Code.encard_le_Lambda_of_subset_closeCodewordsRel hsub
  exact le_antisymm
    (Code.Lambda_le_iff_forall_encard_le.mpr hupper) hlower

end RsKminus2Exact
