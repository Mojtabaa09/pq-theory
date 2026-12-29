import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Folding
import Mathlib.Tactic

open Finset Polynomial

namespace FoldR3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma card_filter_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (p : α × β → Prop) [DecidablePred p] :
    #(univ.filter p) = ∑ a : α, #(univ.filter fun b => p (a, b)) := by
  rw [Finset.card_eq_sum_card_fiberwise (s := univ.filter p) (t := univ)
    (f := Prod.fst) (by simp)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.card_bij (fun x _ => x.2)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨hp, h1⟩ := hx
    have heta : (a, x.2) = x := Prod.ext h1.symm rfl
    rw [heta]
    exact hp
  · intro x hx y hy h
    simp only [mem_filter, mem_univ, true_and] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨(a, b), by simp [hb], rfl⟩

lemma card_filter_prod_ge {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (p : α × β → Prop) [DecidablePred p] (s : Finset α) (n : ℕ)
    (h : ∀ a ∈ s, n ≤ #(univ.filter fun b => p (a, b))) :
    s.card * n ≤ #(univ.filter p) := by
  rw [card_filter_prod_eq_sum]
  calc s.card * n = ∑ _a ∈ s, n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ s, #(univ.filter fun b => p (a, b)) := Finset.sum_le_sum h
    _ ≤ ∑ a : α, #(univ.filter fun b => p (a, b)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          (fun a _ _ => Nat.zero_le _)

lemma card_filter_affine_ne {A B : F} (hB : B ≠ 0) :
    #(univ.filter fun y : F => A + B * y ≠ 0) = Fintype.card F - 1 := by
  have hset : univ.filter (fun y : F => A + B * y ≠ 0) = univ \ {-A / B} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_singleton]
    constructor
    · intro hy hy'
      apply hy
      rw [hy']
      field_simp
      ring
    · intro hy h
      apply hy
      rw [eq_div_iff hB]
      linear_combination h
  rw [hset]
  simp [Finset.card_sdiff]

lemma card_filter_eq_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → Prop) [DecidablePred p] [DecidablePred fun a => p (e a)] :
    #(univ.filter p) = #(univ.filter fun a => p (e a)) := by
  apply Finset.card_bij (fun b _ => e.symm b)
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    rwa [Equiv.apply_symm_apply]
  · intro b _ b' _ hb
    exact e.symm.injective hb
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ⟨e a, ha, by simp⟩

/-- Multilinear form with squarefree-monomial coefficients `c`. -/
def mlForm {n : ℕ} (c : Finset (Fin n) → F) (v : Fin n → F) : F :=
  ∑ S, c S * ∏ i ∈ S, v i

/-- Equivalence splitting off the last variable of a monomial index set. -/
noncomputable def finsetSuccEquiv (n : ℕ) : Finset (Fin (n + 1)) ≃ Finset (Fin n) × Bool where
  toFun S := (S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn,
    decide (Fin.last n ∈ S))
  invFun p := p.1.image Fin.castSucc ∪ (if p.2 then {Fin.last n} else ∅)
  left_inv S := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · by_cases h : Fin.last n ∈ S <;> simp [h]
    · by_cases h : Fin.last n ∈ S <;> simp [h]
  right_inv p := by
    obtain ⟨T, b⟩ := p
    cases b
    · apply Prod.ext
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
        ext j
        simp [(Fin.castSucc_injective n).eq_iff]
      · simp
    · apply Prod.ext
      · simp only [↓reduceIte]
        ext j
        simp [(Fin.castSucc_injective n).eq_iff]
      · simp

lemma mlForm_succ {n : ℕ} (c : Finset (Fin (n + 1)) → F) (v : Fin (n + 1) → F) :
    mlForm c v =
      mlForm (fun T => c (T.image Fin.castSucc)) (Fin.init v) +
        v (Fin.last n) *
          mlForm (fun T => c (insert (Fin.last n) (T.image Fin.castSucc)))
            (Fin.init v) := by
  classical
  rw [mlForm, ← Equiv.sum_comp (finsetSuccEquiv n).symm
    (fun S => c S * ∏ i ∈ S, v i)]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ T : Finset (Fin n), ∀ b : Bool,
      c ((finsetSuccEquiv n).symm (T, b)) *
          ∏ i ∈ (finsetSuccEquiv n).symm (T, b), v i =
        (if b then v (Fin.last n) else 1) *
          ((if b then c (insert (Fin.last n) (T.image Fin.castSucc))
            else c (T.image Fin.castSucc)) *
            ∏ j ∈ T, Fin.init v j) := by
    intro T b
    cases b
    · simp only [finsetSuccEquiv, Equiv.coe_fn_symm_mk, Bool.false_eq_true,
        ↓reduceIte, Finset.union_empty, one_mul]
      rw [Finset.prod_image (fun x _ y _ h => (Fin.castSucc_injective n) h)]
      congr 1
    · simp only [finsetSuccEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte]
      have hdisj : Disjoint (T.image Fin.castSucc) {Fin.last n} := by
        rw [Finset.disjoint_singleton_right]
        simp
      have hunion : T.image Fin.castSucc ∪ {Fin.last n} =
          insert (Fin.last n) (T.image Fin.castSucc) := by
        rw [Finset.insert_eq]
        exact Finset.union_comm _ _
      rw [hunion, Finset.prod_insert (by simp),
        Finset.prod_image (fun x _ y _ h => (Fin.castSucc_injective n) h)]
      have hprod : ∏ x ∈ T, v x.castSucc = ∏ j ∈ T, Fin.init v j :=
        Finset.prod_congr rfl (fun j _ => rfl)
      rw [hprod]
      ring
  rw [Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl
    (fun b _ => hterm T b))]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [mlForm, mlForm, Finset.mul_sum, Finset.sum_add_distrib, add_comm]

/-- Nonzero multilinear form of total degree at most `D` in `n` variables
over a finite field has at least `(q-1)^D q^(n-D)` nonzero values. -/
lemma count_mlForm_ge : ∀ {n D : ℕ} (c : Finset (Fin n) → F),
    (∀ S, D < #S → c S = 0) → (∃ S, c S ≠ 0) → D ≤ n →
    (Fintype.card F - 1) ^ D * Fintype.card F ^ (n - D) ≤
      #(univ.filter fun v : Fin n → F => mlForm c v ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro D c _ hne hD
    have hD0 : D = 0 := by omega
    subst hD0
    obtain ⟨S, hS⟩ := hne
    have hSeq : S = ∅ := by
      ext i
      exact i.elim0
    subst hSeq
    have hfilter : (univ.filter fun v : Fin 0 → F => mlForm c v ≠ 0) = univ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, iff_true]
      have hml : mlForm c v = c ∅ := by
        have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
          ext S
          simp only [mem_univ, mem_singleton, true_iff]
          ext i
          exact i.elim0
        rw [mlForm, huniv, Finset.sum_singleton, Finset.prod_empty, mul_one]
      rw [hml]
      exact hS
    rw [hfilter]
    simp
  | succ n ih =>
    intro D c hdeg hne hD
    classical
    set c0 : Finset (Fin n) → F := fun T => c (T.image Fin.castSucc) with hc0
    set c1 : Finset (Fin n) → F :=
      fun T => c (insert (Fin.last n) (T.image Fin.castSucc)) with hc1
    have hcard_image : ∀ T : Finset (Fin n), #(T.image Fin.castSucc) = #T :=
      fun T => Finset.card_image_of_injective _ (Fin.castSucc_injective n)
    -- Transfer counting to pairs `(v', x)` via `Fin.snoc`.
    have htransfer : #(univ.filter fun v : Fin (n + 1) → F => mlForm c v ≠ 0) =
        #(univ.filter fun p : (Fin n → F) × F =>
          mlForm c0 p.1 + p.2 * mlForm c1 p.1 ≠ 0) := by
      let e : ((Fin n → F) × F) ≃ (Fin (n + 1) → F) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun v => (Fin.init v, v (Fin.last n))
          left_inv := fun ⟨v', x⟩ => by simp
          right_inv := fun v => by
            funext i
            rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
            · simp [Fin.snoc_castSucc, Fin.init]
            · simp }
      rw [card_filter_eq_of_equiv e]
      congr 1
      apply Finset.filter_congr
      intro p _
      obtain ⟨v', x⟩ := p
      change mlForm c (Fin.snoc v' x) ≠ 0 ↔
        mlForm c0 v' + x * mlForm c1 v' ≠ 0
      rw [mlForm_succ]
      simp [hc0, hc1]
    rw [htransfer]
    by_cases h1 : ∃ T, c1 T ≠ 0
    · obtain ⟨T, hT⟩ := h1
      have hDpos : 0 < D := by
        by_contra hcon
        push Not at hcon
        interval_cases D
        apply hT
        apply hdeg
        have : 0 < #(insert (Fin.last n) (T.image Fin.castSucc)) :=
          Finset.card_pos.mpr ⟨Fin.last n, Finset.mem_insert_self _ _⟩
        omega
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      have hdeg1 : ∀ S, D' < #S → c1 S = 0 := by
        intro S hS
        apply hdeg
        have hlast : Fin.last n ∉ S.image Fin.castSucc := by simp
        rw [Finset.card_insert_of_notMem hlast, hcard_image]
        omega
      have hcount1 := ih c1 hdeg1 ⟨T, hT⟩ (by omega)
      have hfiber : ∀ v' ∈ univ.filter (fun v' : Fin n → F => mlForm c1 v' ≠ 0),
          Fintype.card F - 1 ≤
            #(univ.filter fun x : F =>
              mlForm c0 v' + x * mlForm c1 v' ≠ 0) := by
        intro v' hv'
        simp only [mem_filter, mem_univ, true_and] at hv'
        have heq : (univ.filter fun x : F =>
              mlForm c0 v' + x * mlForm c1 v' ≠ 0) =
            univ.filter fun x : F => mlForm c0 v' + mlForm c1 v' * x ≠ 0 := by
          apply Finset.filter_congr
          intro x _
          rw [mul_comm x]
        rw [heq, card_filter_affine_ne hv']
      have h := card_filter_prod_ge
        (fun p : (Fin n → F) × F => mlForm c0 p.1 + p.2 * mlForm c1 p.1 ≠ 0)
        (univ.filter fun v' : Fin n → F => mlForm c1 v' ≠ 0)
        (Fintype.card F - 1) hfiber
      calc (Fintype.card F - 1) ^ (D' + 1) *
            Fintype.card F ^ (n + 1 - (D' + 1))
          = ((Fintype.card F - 1) ^ D' * Fintype.card F ^ (n - D')) *
              (Fintype.card F - 1) := by
            rw [pow_succ]
            have : n + 1 - (D' + 1) = n - D' := by omega
            rw [this]
            ring
        _ ≤ #(univ.filter fun v' : Fin n → F => mlForm c1 v' ≠ 0) *
              (Fintype.card F - 1) :=
            Nat.mul_le_mul_right _ hcount1
        _ ≤ #(univ.filter fun p : (Fin n → F) × F =>
              mlForm c0 p.1 + p.2 * mlForm c1 p.1 ≠ 0) := h
    · have hc1zero : ∀ T, c1 T = 0 := by
        intro T
        by_contra hT
        exact h1 ⟨T, hT⟩
      have hne0 : ∃ T, c0 T ≠ 0 := by
        obtain ⟨S, hS⟩ := hne
        set T := S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn with hT
        by_cases hlast : Fin.last n ∈ S
        · exfalso
          apply hS
          have hSeq : S = insert (Fin.last n) (T.image Fin.castSucc) := by
            ext i
            rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
            · simp [hT, (Fin.castSucc_injective n).eq_iff]
            · simp [hlast]
          rw [hSeq]
          exact hc1zero T
        · refine ⟨T, ?_⟩
          have hSeq : S = T.image Fin.castSucc := by
            ext i
            rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
            · simp [hT, (Fin.castSucc_injective n).eq_iff]
            · simp [hlast]
          rw [hc0]
          simp only
          rw [← hSeq]
          exact hS
      -- Apply IH with degree `min D n`.
      have hdeg0 : ∀ S, min D n < #S → c0 S = 0 := by
        intro S hS
        by_cases hDn : D ≤ n
        · apply hdeg
          rw [hcard_image]
          have : min D n = D := by omega
          omega
        · exfalso
          have hScard : #S ≤ n := by
            calc #S ≤ #(univ : Finset (Fin n)) := Finset.card_le_card (Finset.subset_univ S)
              _ = n := by simp
          have : min D n = n := by omega
          omega
      have hcount0 := ih c0 hdeg0 hne0 (by omega)
      have hfiber : ∀ v' ∈ univ.filter (fun v' : Fin n → F => mlForm c0 v' ≠ 0),
          Fintype.card F ≤
            #(univ.filter fun x : F =>
              mlForm c0 v' + x * mlForm c1 v' ≠ 0) := by
        intro v' hv'
        simp only [mem_filter, mem_univ, true_and] at hv'
        have h1zero : mlForm c1 v' = 0 := by
          rw [mlForm]
          apply Finset.sum_eq_zero
          intro S _
          rw [hc1zero S, zero_mul]
        have hset : (univ.filter fun x : F =>
              mlForm c0 v' + x * mlForm c1 v' ≠ 0) = univ := by
          ext x
          simp [h1zero, hv']
        rw [hset, card_univ]
      have h := card_filter_prod_ge
        (fun p : (Fin n → F) × F => mlForm c0 p.1 + p.2 * mlForm c1 p.1 ≠ 0)
        (univ.filter fun v' : Fin n → F => mlForm c0 v' ≠ 0)
        (Fintype.card F) hfiber
      by_cases hDn : D ≤ n
      · have hmin : min D n = D := by omega
        rw [hmin] at hcount0
        calc (Fintype.card F - 1) ^ D * Fintype.card F ^ (n + 1 - D)
            = ((Fintype.card F - 1) ^ D * Fintype.card F ^ (n - D)) *
                Fintype.card F := by
              have : n + 1 - D = (n - D) + 1 := by omega
              rw [this, pow_succ]
              ring
          _ ≤ #(univ.filter fun v' : Fin n → F => mlForm c0 v' ≠ 0) *
                Fintype.card F :=
              Nat.mul_le_mul_right _ hcount0
          _ ≤ #(univ.filter fun p : (Fin n → F) × F =>
                mlForm c0 p.1 + p.2 * mlForm c1 p.1 ≠ 0) := h
      · have hD' : D = n + 1 := by omega
        subst hD'
        have hmin : min (n + 1) n = n := by omega
        rw [hmin] at hcount0
        simp only [Nat.sub_self, pow_zero, mul_one] at hcount0
        calc (Fintype.card F - 1) ^ (n + 1) *
              Fintype.card F ^ (n + 1 - (n + 1))
            = (Fintype.card F - 1) ^ n * (Fintype.card F - 1) := by
              simp [pow_succ]
          _ ≤ (Fintype.card F - 1) ^ n * Fintype.card F :=
              Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ ≤ #(univ.filter fun v' : Fin n → F => mlForm c0 v' ≠ 0) *
                Fintype.card F :=
              Nat.mul_le_mul_right _ hcount0
          _ ≤ #(univ.filter fun p : (Fin n → F) × F =>
                mlForm c0 p.1 + p.2 * mlForm c1 p.1 ≠ 0) := h


/-- Variable index: round `j`, component `r` (`0 = θ`, `1 = α`, `2 = β`). -/
def idx (j r : Fin 3) : Fin 9 :=
  ⟨3 * j.val + r.val, by have hj := j.isLt; have hr := r.isLt; omega⟩

lemma idx_val (j r : Fin 3) : (idx j r).val = 3 * j.val + r.val := rfl

/-- Bit `j` of the row index `k : Fin 8`. -/
def bit (k : Fin 8) (j : Fin 3) : Prop := (k.val / 2 ^ j.val) % 2 = 1

instance (k : Fin 8) (j : Fin 3) : Decidable (bit k j) := by
  unfold bit
  infer_instance

lemma fin8_ext_bit {k k' : Fin 8} (h : ∀ j, bit k j ↔ bit k' j) : k = k' := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases k <;> fin_cases k' <;> revert h0 h1 h2 <;> decide

/-- Rounds contributing an `α` variable to the monomial `(k, B, U)`. -/
def Aset (k : Fin 8) (B U : Finset (Fin 3)) : Finset (Fin 3) :=
  univ.filter fun j => j ∉ B ∧ (¬ bit k j ∨ j ∈ U)

/-- Rounds contributing a `θ` variable to the monomial `(k, B, U)`. -/
def Tset (k : Fin 8) (B U : Finset (Fin 3)) : Finset (Fin 3) :=
  univ.filter fun j => bit k j ∧ (j ∈ B ∨ j ∈ U)

/-- Monomial index set of the term `(k, B, U)`: `B` = rounds choosing the
`β x` part, `U` = rounds choosing the `θ α` part. -/
def Sset (k : Fin 8) (B U : Finset (Fin 3)) : Finset (Fin 9) :=
  (B.image fun j => idx j 2) ∪ ((Aset k B U).image fun j => idx j 1) ∪
    ((Tset k B U).image fun j => idx j 0)

def validTriple (k : Fin 8) (B U : Finset (Fin 3)) : Prop :=
  ∀ j ∈ U, bit k j ∧ j ∉ B

instance (k : Fin 8) (B U : Finset (Fin 3)) : Decidable (validTriple k B U) := by
  unfold validTriple
  infer_instance

lemma mem_Sset_beta {k : Fin 8} {B U : Finset (Fin 3)} {j : Fin 3} :
    idx j 2 ∈ Sset k B U ↔ j ∈ B := by
  constructor
  · intro h
    simp only [Sset, mem_union, mem_image] at h
    rcases h with (⟨j', hj', h⟩ | ⟨j', hj', h⟩) | ⟨j', hj', h⟩
    · have hv := congrArg Fin.val h
      simp only [idx_val] at hv
      have hj1 := j.isLt
      have hj2 := j'.isLt
      have : j' = j := Fin.ext (by omega)
      rwa [this] at hj'
    · have hv := congrArg Fin.val h
      simp only [idx_val] at hv
      have hj1 := j.isLt
      have hj2 := j'.isLt
      omega
    · have hv := congrArg Fin.val h
      simp only [idx_val] at hv
      have hj1 := j.isLt
      have hj2 := j'.isLt
      omega
  · intro h
    simp only [Sset, mem_union, mem_image]
    exact Or.inl (Or.inl ⟨j, h, rfl⟩)

lemma mem_Sset_alpha {k : Fin 8} {B U : Finset (Fin 3)} {j : Fin 3} :
    idx j 1 ∈ Sset k B U ↔ j ∈ Aset k B U := by
  constructor
  · intro h
    simp only [Sset, mem_union, mem_image] at h
    rcases h with (⟨j', hj', h⟩ | ⟨j', hj', h⟩) | ⟨j', hj', h⟩
    · have hv := congrArg Fin.val h
      simp only [idx_val] at hv
      have hj1 := j.isLt
      have hj2 := j'.isLt
      omega
    · have hv := congrArg Fin.val h
      simp only [idx_val] at hv
      have hj1 := j.isLt
      have hj2 := j'.isLt
      have : j' = j := Fin.ext (by omega)
      rwa [this] at hj'
    · have hv := congrArg Fin.val h
      simp only [idx_val] at hv
      have hj1 := j.isLt
      have hj2 := j'.isLt
      omega
  · intro h
    simp only [Sset, mem_union, mem_image]
    exact Or.inl (Or.inr ⟨j, h, rfl⟩)

lemma mem_Sset_theta {k : Fin 8} {B U : Finset (Fin 3)} {j : Fin 3} :
    idx j 0 ∈ Sset k B U ↔ j ∈ Tset k B U := by
  constructor
  · intro h
    simp only [Sset, mem_union, mem_image] at h
    rcases h with (⟨j', hj', h⟩ | ⟨j', hj', h⟩) | ⟨j', hj', h⟩
    · have hv := congrArg Fin.val h
      simp only [idx_val] at hv
      have hj1 := j.isLt
      have hj2 := j'.isLt
      omega
    · have hv := congrArg Fin.val h
      simp only [idx_val] at hv
      have hj1 := j.isLt
      have hj2 := j'.isLt
      omega
    · have hv := congrArg Fin.val h
      simp only [idx_val] at hv
      have hj1 := j.isLt
      have hj2 := j'.isLt
      have : j' = j := Fin.ext (by omega)
      rwa [this] at hj'
  · intro h
    simp only [Sset, mem_union, mem_image]
    exact Or.inr ⟨j, h, rfl⟩

lemma Sset_injective {k k' : Fin 8} {B B' U U' : Finset (Fin 3)}
    (hv : validTriple k B U) (hv' : validTriple k' B' U')
    (h : Sset k B U = Sset k' B' U') : k = k' ∧ B = B' ∧ U = U' := by
  have hB : B = B' := by
    ext j
    rw [← mem_Sset_beta, ← mem_Sset_beta, h]
  have hU : U = U' := by
    ext j
    have hdecode : ∀ (k : Fin 8) (B U : Finset (Fin 3)),
        validTriple k B U → (j ∈ U ↔ idx j 0 ∈ Sset k B U ∧ j ∉ B) := by
      intro k B U hv
      constructor
      · intro hj
        obtain ⟨hbit, hjB⟩ := hv j hj
        refine ⟨?_, hjB⟩
        rw [mem_Sset_theta]
        simp only [Tset, mem_filter, mem_univ, true_and]
        exact ⟨hbit, Or.inr hj⟩
      · rintro ⟨hθ, hjB⟩
        rw [mem_Sset_theta] at hθ
        simp only [Tset, mem_filter, mem_univ, true_and] at hθ
        rcases hθ.2 with hj | hj
        · exact absurd hj hjB
        · exact hj
    rw [hdecode k B U hv, hdecode k' B' U' hv', h, hB]
  have hk : k = k' := by
    apply fin8_ext_bit
    intro j
    have hdecode : ∀ (k : Fin 8) (B U : Finset (Fin 3)),
        validTriple k B U →
        (bit k j ↔ idx j 0 ∈ Sset k B U ∨
          (idx j 1 ∉ Sset k B U ∧ idx j 2 ∉ Sset k B U)) := by
      intro k B U hv
      rw [mem_Sset_theta, mem_Sset_alpha, mem_Sset_beta]
      simp only [Tset, Aset, mem_filter, mem_univ, true_and]
      by_cases hjB : j ∈ B <;> by_cases hjU : j ∈ U <;> by_cases hbit : bit k j <;>
        simp_all [validTriple]
    rw [hdecode k B U hv, hdecode k' B' U' hv', h]
  exact ⟨hk, hB, hU⟩

lemma card_Sset_le (k : Fin 8) (B U : Finset (Fin 3)) : #(Sset k B U) ≤ 6 := by
  have h1 : #(Sset k B U) ≤ #B + #(Aset k B U) + #(Tset k B U) := by
    calc #(Sset k B U)
        ≤ #((B.image fun j => idx j 2) ∪ ((Aset k B U).image fun j => idx j 1)) +
            #((Tset k B U).image fun j => idx j 0) := Finset.card_union_le _ _
      _ ≤ (#(B.image fun j => idx j 2) + #((Aset k B U).image fun j => idx j 1)) +
            #((Tset k B U).image fun j => idx j 0) :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ #B + #(Aset k B U) + #(Tset k B U) := by
          have e1 := Finset.card_image_le (s := B) (f := fun j => idx j 2)
          have e2 := Finset.card_image_le (s := Aset k B U) (f := fun j => idx j 1)
          have e3 := Finset.card_image_le (s := Tset k B U) (f := fun j => idx j 0)
          omega
  have h2 : #B + #(Aset k B U) ≤ 3 := by
    have hdisj : Disjoint B (Aset k B U) := by
      rw [Finset.disjoint_left]
      intro j hjB hjA
      simp only [Aset, mem_filter, mem_univ, true_and] at hjA
      exact hjA.1 hjB
    have hcard := Finset.card_union_of_disjoint hdisj
    have hle : #(B ∪ Aset k B U) ≤ 3 := by
      calc #(B ∪ Aset k B U) ≤ #(univ : Finset (Fin 3)) :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 3 := by simp
    omega
  have h3 : #(Tset k B U) ≤ 3 := by
    calc #(Tset k B U) ≤ #(univ : Finset (Fin 3)) :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 3 := by simp
  omega

/-- Coefficient of the monomial `S` in the divided-difference form. -/
def coeff (L : Fin 8 → ℕ → F) (S : Finset (Fin 9)) : F :=
  ∑ k, ∑ B, ∑ U, if validTriple k B U ∧ Sset k B U = S then L k #B else 0

lemma coeff_eq_zero_of_card_gt {L : Fin 8 → ℕ → F} {S : Finset (Fin 9)}
    (hS : 6 < #S) : coeff L S = 0 := by
  rw [coeff]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro B _
  apply Finset.sum_eq_zero
  intro U _
  split_ifs with h
  · have := card_Sset_le k B U
    rw [h.2] at this
    omega
  · rfl

lemma coeff_ne_zero {L : Fin 8 → ℕ → F} {k : Fin 8} {m : ℕ}
    (hm : m ≤ 3) (hL : L k m ≠ 0) : ∃ S, coeff L S ≠ 0 := by
  obtain ⟨B, -, hBcard⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin 3))) (n := m) (by simp; omega)
  refine ⟨Sset k B ∅, ?_⟩
  have hcoeff : coeff L (Sset k B ∅) = L k m := by
    rw [coeff]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single B]
      · rw [Finset.sum_eq_single ∅]
        · rw [if_pos ⟨by simp [validTriple], rfl⟩, hBcard]
        · intro U _ hU
          split_ifs with h
          · obtain ⟨-, -, hU'⟩ := Sset_injective h.1 (by simp [validTriple]) h.2
            exact absurd hU' hU
          · rfl
        · simp
      · intro B' _ hB'
        apply Finset.sum_eq_zero
        intro U _
        split_ifs with h
        · obtain ⟨-, hB'', -⟩ := Sset_injective h.1 (by simp [validTriple]) h.2
          exact absurd hB'' hB'
        · rfl
      · simp
    · intro k' _ hk'
      apply Finset.sum_eq_zero
      intro B' _
      apply Finset.sum_eq_zero
      intro U _
      split_ifs with h
      · obtain ⟨hk'', -, -⟩ := Sset_injective h.1 (by simp [validTriple]) h.2
        exact absurd hk'' hk'
      · rfl
    · simp
  rw [hcoeff]
  exact hL

/-- The divided-difference form as a multilinear form in the nine
challenge variables. -/
def Fform (L : Fin 8 → ℕ → F) (u : Fin 9 → F) : F := mlForm (coeff L) u

lemma count_Fform_ge {L : Fin 8 → ℕ → F}
    (hL : ∃ k m, m ≤ 3 ∧ L k m ≠ 0) :
    Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6 ≤
      #(univ.filter fun u : Fin 9 → F => Fform L u ≠ 0) := by
  obtain ⟨k, m, hm, hkm⟩ := hL
  have h := count_mlForm_ge (coeff L)
    (fun S hS => coeff_eq_zero_of_card_gt hS)
    (coeff_ne_zero hm hkm) (by norm_num : 6 ≤ 9)
  have heq : (Fintype.card F - 1) ^ 6 * Fintype.card F ^ (9 - 6) =
      Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6 := by
    norm_num
    ring
  rw [heq] at h
  exact h

/-- One round's chosen piece of the factor, as a monomial in `u`. -/
def piece (k : Fin 8) (B U : Finset (Fin 3)) (u : Fin 9 → F) (j : Fin 3) : F :=
  if j ∈ U ∧ (¬ bit k j ∨ j ∈ B) then 0
  else if j ∈ B then (if bit k j then u (idx j 0) * u (idx j 2) else u (idx j 2))
  else if j ∈ U then u (idx j 0) * u (idx j 1)
  else if bit k j then 1 else u (idx j 1)

lemma prod_ite_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (f : ι → F) :
    ∏ j, (if j ∈ s then f j else 1) = ∏ j ∈ s, f j := by
  rw [← Finset.prod_subset (Finset.subset_univ s)]
  · apply Finset.prod_congr rfl
    intro j hj
    rw [if_pos hj]
  · intro j _ hj
    rw [if_neg hj]

lemma prod_Sset_eq_prod_piece {k : Fin 8} {B U : Finset (Fin 3)}
    (hv : validTriple k B U) (u : Fin 9 → F) :
    ∏ i ∈ Sset k B U, u i = ∏ j, piece k B U u j := by
  classical
  have hdisj1 : Disjoint (B.image fun j => idx j 2)
      ((Aset k B U).image fun j => idx j 1) := by
    rw [Finset.disjoint_left]
    rintro i hi hi'
    simp only [mem_image] at hi hi'
    obtain ⟨j, -, rfl⟩ := hi
    obtain ⟨j', -, h⟩ := hi'
    have hv' := congrArg Fin.val h
    simp only [idx_val] at hv'
    have h1 := j.isLt
    have h2 := j'.isLt
    omega
  have hdisj2 : Disjoint ((B.image fun j => idx j 2) ∪
      ((Aset k B U).image fun j => idx j 1))
      ((Tset k B U).image fun j => idx j 0) := by
    rw [Finset.disjoint_left]
    rintro i hi hi'
    simp only [mem_union, mem_image] at hi
    simp only [mem_image] at hi'
    obtain ⟨j', -, h⟩ := hi'
    rcases hi with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;>
      · have hv' := congrArg Fin.val h
        simp only [idx_val] at hv'
        have h1 := j.isLt
        have h2 := j'.isLt
        omega
  have hinj : ∀ r : Fin 3, ∀ a ∈ (univ : Finset (Fin 3)),
      ∀ b ∈ (univ : Finset (Fin 3)), idx a r = idx b r → a = b := by
    intro r a _ b _ h
    have hv' := congrArg Fin.val h
    simp only [idx_val] at hv'
    exact Fin.ext (by omega)
  have hLHS : ∏ i ∈ Sset k B U, u i =
      (∏ j ∈ B, u (idx j 2)) * (∏ j ∈ Aset k B U, u (idx j 1)) *
        (∏ j ∈ Tset k B U, u (idx j 0)) := by
    rw [Sset, Finset.prod_union hdisj2, Finset.prod_union hdisj1,
      Finset.prod_image (fun a _ b _ h => hinj 2 a (mem_univ a) b (mem_univ b) h),
      Finset.prod_image (fun a _ b _ h => hinj 1 a (mem_univ a) b (mem_univ b) h),
      Finset.prod_image (fun a _ b _ h => hinj 0 a (mem_univ a) b (mem_univ b) h)]
  rw [hLHS]
  have hpiece : ∀ j : Fin 3, piece k B U u j =
      (if j ∈ B then u (idx j 2) else if j ∈ Aset k B U then u (idx j 1) else 1) *
        (if j ∈ Tset k B U then u (idx j 0) else 1) := by
    intro j
    by_cases hjB : j ∈ B <;> by_cases hjU : j ∈ U <;> by_cases hbit : bit k j <;>
      simp [piece, Aset, Tset, hjB, hjU, hbit, validTriple] at hv ⊢ <;>
      first | ring | tauto | simp_all
  rw [Finset.prod_congr rfl (fun j _ => hpiece j), Finset.prod_mul_distrib,
    prod_ite_mem]
  congr 1
  -- `∏ j, (if j ∈ B then β else if j ∈ Aset then α else 1) = ∏ B β * ∏ Aset α`
  have hsplit := Finset.prod_filter_mul_prod_filter_not univ
    (fun j => j ∈ B)
    (fun j => if j ∈ B then u (idx j 2)
      else if j ∈ Aset k B U then u (idx j 1) else 1)
  rw [← hsplit]
  congr 1
  · have hfilter : univ.filter (fun j => j ∈ B) = B := by
      ext j
      simp
    rw [hfilter]
    apply Finset.prod_congr rfl
    intro j hj
    rw [if_pos hj]
  · have hA : Aset k B U ⊆ univ.filter (fun j => ¬ j ∈ B) := by
      intro j hj
      simp only [Aset, mem_filter, mem_univ, true_and] at hj ⊢
      exact hj.1
    rw [← Finset.prod_subset hA]
    · apply Finset.prod_congr rfl
      intro j hj
      simp only [Aset, mem_filter, mem_univ, true_and] at hj
      rw [if_neg hj.1, if_pos (by
        simp only [Aset, mem_filter, mem_univ, true_and]
        exact hj)]
    · intro j hj hjA
      simp only [mem_filter, mem_univ, true_and] at hj
      rw [if_neg hj, if_neg hjA]

lemma Fform_eq_sum_piece (L : Fin 8 → ℕ → F) (u : Fin 9 → F) :
    Fform L u = ∑ k, ∑ B, ∑ U,
      if validTriple k B U then L k #B * ∏ j, piece k B U u j else 0 := by
  classical
  have step1 : Fform L u = ∑ k, ∑ B, ∑ U,
      if validTriple k B U then L k #B * ∏ i ∈ Sset k B U, u i else 0 := by
    rw [Fform, mlForm]
    have hexpand : ∀ S : Finset (Fin 9), coeff L S * ∏ i ∈ S, u i =
        ∑ k, ∑ B, ∑ U,
          (if validTriple k B U ∧ Sset k B U = S then L k #B else 0) *
            ∏ i ∈ S, u i := by
      intro S
      rw [coeff, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun S _ => hexpand S)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro B _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro U _
    by_cases hv : validTriple k B U
    · rw [if_pos hv]
      rw [Finset.sum_eq_single (Sset k B U)]
      · rw [if_pos ⟨hv, rfl⟩]
      · intro S _ hS
        rw [if_neg (by rintro ⟨-, h⟩; exact hS h.symm), zero_mul]
      · simp
    · rw [if_neg hv]
      apply Finset.sum_eq_zero
      intro S _
      rw [if_neg (fun h => hv h.1), zero_mul]
  rw [step1]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro U _
  by_cases hv : validTriple k B U
  · rw [if_pos hv, if_pos hv, prod_Sset_eq_prod_piece hv]
  · rw [if_neg hv, if_neg hv]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Challenge variables of `c` as a function on `Fin 9`. -/
def uOf (c : Fin 3 → F × F × F) : Fin 9 → F :=
  ![(c 0).1, (c 0).2.1, (c 0).2.2, (c 1).1, (c 1).2.1, (c 1).2.2,
    (c 2).1, (c 2).2.1, (c 2).2.2]

lemma uOf_idx_zero (c : Fin 3 → F × F × F) (j : Fin 3) :
    uOf c (idx j 0) = (c j).1 := by
  fin_cases j <;> rfl

lemma uOf_idx_one (c : Fin 3 → F × F × F) (j : Fin 3) :
    uOf c (idx j 1) = (c j).2.1 := by
  fin_cases j <;> rfl

lemma uOf_idx_two (c : Fin 3 → F × F × F) (j : Fin 3) :
    uOf c (idx j 2) = (c j).2.2 := by
  fin_cases j <;> rfl

/-- Round factor for row `k`, round `j`, at abscissa `x`. -/
def factor (k : Fin 8) (u : Fin 9 → F) (x : F) (j : Fin 3) : F :=
  if bit k j then 1 + u (idx j 0) * (u (idx j 1) + u (idx j 2) * x)
  else u (idx j 1) + u (idx j 2) * x

/-- Folded value at a point with column `col` and abscissa `x`. -/
def gval (col : Fin 8 → F) (u : Fin 9 → F) (x : F) : F :=
  ∑ k, (∏ j, factor k u x j) * col k

lemma foldWords_eq_gval (domain : ι ↪ F) (c : Fin 3 → F × F × F)
    (f : Fin (2 ^ 3) → ι → F) (i : ι) :
    ReedSolomon.foldWords domain 3 c f i =
      gval (fun k => f k i) (uOf c) (domain i) := by
  simp [ReedSolomon.foldWords, ReedSolomon.foldRows, ReedSolomon.foldRoundWords,
    ReedSolomon.equalDegreeWord, Fin.evens, Fin.odds, Fin.tail,
    gval, factor, bit, Fin.prod_univ_three, uOf_idx_zero, uOf_idx_one,
    uOf_idx_two, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  norm_num
  ring

lemma foldPolynomials_eval_eq_gval (c : Fin 3 → F × F × F)
    (W : Fin (2 ^ 3) → F[X]) (x : F) :
    (ReedSolomon.foldPolynomials 3 c W).eval x =
      gval (fun k => (W k).eval x) (uOf c) x := by
  simp [ReedSolomon.foldPolynomials, ReedSolomon.foldRows,
    ReedSolomon.foldRoundPolynomials, ReedSolomon.affineMultiplier,
    Fin.evens, Fin.odds, Fin.tail,
    gval, factor, bit, Fin.prod_univ_three, uOf_idx_zero, uOf_idx_one,
    uOf_idx_two, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  norm_num
  ring

/-- Degree bound for folded polynomials, any number of rounds. -/
lemma foldPolynomials_degree_le : ∀ (r d : ℕ) (c : Fin r → F × F × F)
    (W : Fin (2 ^ r) → F[X]), (∀ k, (W k).degree ≤ d) →
    (ReedSolomon.foldPolynomials r c W).degree ≤ d + r := by
  intro r
  induction r with
  | zero =>
    intro d c W hW
    simpa [ReedSolomon.foldPolynomials, ReedSolomon.foldRows] using hW 0
  | succ r ih =>
    intro d c W hW
    have hround : ∀ i, (ReedSolomon.foldRoundPolynomials (c 0) W i).degree ≤ d + 1 := by
      intro i
      rw [ReedSolomon.foldRoundPolynomials]
      refine le_trans (Polynomial.degree_add_le _ _) ?_
      apply max_le
      · exact le_trans (hW _) (by exact_mod_cast Nat.le_succ d)
      · refine le_trans (Polynomial.degree_mul_le _ _) ?_
        have h1 := ReedSolomon.degree_affineMultiplier_le (c 0).2.1 (c 0).2.2
        have h2 : (Fin.evens W i + C (c 0).1 * Fin.odds W i).degree ≤ d := by
          refine le_trans (Polynomial.degree_add_le _ _) ?_
          apply max_le
          · exact hW _
          · refine le_trans (Polynomial.degree_mul_le _ _) ?_
            have hC : (C (c 0).1 : F[X]).degree ≤ 0 := Polynomial.degree_C_le
            calc (C (c 0).1).degree + (Fin.odds W i).degree
                ≤ 0 + d := add_le_add hC (hW _)
              _ = d := by simp
        calc (ReedSolomon.affineMultiplier (c 0).2.1 (c 0).2.2).degree +
              (Fin.evens W i + C (c 0).1 * Fin.odds W i).degree
            ≤ 1 + d := add_le_add h1 h2
          _ = d + 1 := by ring
    have h := ih (d + 1) (Fin.tail c) (ReedSolomon.foldRoundPolynomials (c 0) W)
      hround
    have heq : ReedSolomon.foldPolynomials (r + 1) c W =
        ReedSolomon.foldPolynomials r (Fin.tail c)
          (ReedSolomon.foldRoundPolynomials (c 0) W) := rfl
    rw [heq]
    refine le_trans h ?_
    exact_mod_cast (by omega : d + 1 + r ≤ d + (r + 1))

/-- Per-round piece with boolean choices `b` (choose `β x`) and
`w` (choose `θ α`). -/
def piece1 (k : Fin 8) (u : Fin 9 → F) (j : Fin 3) (b w : Bool) : F :=
  if w ∧ (¬ bit k j ∨ b) then 0
  else if b then (if bit k j then u (idx j 0) * u (idx j 2) else u (idx j 2))
  else if w then u (idx j 0) * u (idx j 1)
  else if bit k j then 1 else u (idx j 1)

lemma piece_eq_piece1 (k : Fin 8) (B U : Finset (Fin 3)) (u : Fin 9 → F)
    (j : Fin 3) :
    piece k B U u j = piece1 k u j (decide (j ∈ B)) (decide (j ∈ U)) := by
  by_cases hjB : j ∈ B <;> by_cases hjU : j ∈ U <;> by_cases hbit : bit k j <;>
    simp [piece, piece1, hjB, hjU, hbit]

lemma factor_eq_sum_piece1 (k : Fin 8) (u : Fin 9 → F) (x : F) (j : Fin 3) :
    factor k u x j = ∑ p : Bool × Bool,
      piece1 k u j p.1 p.2 * x ^ (if p.1 then 1 else 0) := by
  by_cases hbit : bit k j <;>
    simp [factor, piece1, hbit, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

lemma prod_factor_eq_sum_piece (k : Fin 8) (u : Fin 9 → F) (x : F) :
    ∏ j, factor k u x j =
      ∑ B, ∑ U, (∏ j, piece k B U u j) * x ^ #B := by
  classical
  have hexpand : ∏ j, factor k u x j =
      ∑ choice : Fin 3 → Bool × Bool,
        ∏ j, piece1 k u j (choice j).1 (choice j).2 *
          x ^ (if (choice j).1 then 1 else 0) := by
    rw [Finset.prod_congr rfl (fun j _ => factor_eq_sum_piece1 k u x j)]
    exact Fintype.prod_sum _
  rw [hexpand]
  let e : (Finset (Fin 3) × Finset (Fin 3)) ≃ (Fin 3 → Bool × Bool) :=
    { toFun := fun p j => (decide (j ∈ p.1), decide (j ∈ p.2))
      invFun := fun choice =>
        (univ.filter fun j => (choice j).1, univ.filter fun j => (choice j).2)
      left_inv := fun ⟨B, U⟩ => by
        apply Prod.ext <;> ext j <;> simp
      right_inv := fun choice => by
        funext j
        cases h : choice j with
        | mk b w => cases b <;> cases w <;> simp [h] }
  rw [← Equiv.sum_comp e
    (fun choice : Fin 3 → Bool × Bool =>
      ∏ j, piece1 k u j (choice j).1 (choice j).2 *
        x ^ (if (choice j).1 then 1 else 0))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro U _
  have hterm : ∀ j : Fin 3,
      piece1 k u j (decide (j ∈ B)) (decide (j ∈ U)) *
          x ^ (if decide (j ∈ B) then 1 else 0) =
        piece k B U u j * (if j ∈ B then x else 1) := by
    intro j
    rw [← piece_eq_piece1]
    by_cases hjB : j ∈ B <;> simp [hjB]
  show (∏ j, piece1 k u j (decide (j ∈ B)) (decide (j ∈ U)) *
        x ^ (if decide (j ∈ B) then 1 else 0)) = _
  rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_mul_distrib,
    prod_ite_mem, Finset.prod_const]

/-- Lagrange weights over the domain index type. -/
def lam (x : ι → F) (i : ι) : F :=
  (∏ j ∈ univ.erase i, (x i - x j))⁻¹

/-- Moments `L k m = Σ_i λ_i x_i^m f k i`. -/
def Lval (x : ι → F) (f : Fin 8 → ι → F) (k : Fin 8) (m : ℕ) : F :=
  ∑ i, lam x i * x i ^ m * f k i

lemma sum_lam_gval (x : ι → F) (f : Fin 8 → ι → F) (u : Fin 9 → F) :
    ∑ i, lam x i * gval (fun k => f k i) u (x i) = Fform (Lval x f) u := by
  classical
  rw [Fform_eq_sum_piece]
  have hexpand : ∀ i : ι, lam x i * gval (fun k => f k i) u (x i) =
      ∑ k, ∑ B, ∑ U, (∏ j, piece k B U u j) *
        (lam x i * x i ^ #B * f k i) := by
    intro i
    rw [gval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [prod_factor_eq_sum_piece, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    ring
  rw [Finset.sum_congr rfl (fun i _ => hexpand i)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  by_cases hv : validTriple k B U
  · rw [if_pos hv, Lval, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [if_neg hv]
    rw [validTriple] at hv
    push Not at hv
    obtain ⟨j, hjU, hj⟩ := hv
    have hpiece0 : piece k B U u j = 0 := by
      simp only [piece]
      rw [if_pos ⟨hjU, by tauto⟩]
    have hprod0 : ∏ j, piece k B U u j = 0 :=
      Finset.prod_eq_zero (mem_univ j) hpiece0
    rw [Finset.sum_congr rfl (g := fun _ : ι => (0 : F)) (fun i _ => by
      rw [hprod0, zero_mul])]
    simp


section Characterization

variable {domain : ι ↪ F} {d : ℕ} (hcard : Fintype.card ι = d + 5)

include hcard in
lemma coeff_top_eq_sum_lam {P : F[X]} (hP : P.degree < d + 5) :
    P.coeff (d + 4) = ∑ i, lam domain i * P.eval (domain i) := by
  have h := Lagrange.coeff_eq_sum (s := univ) (v := domain)
    domain.injective.injOn (P := P) (by
      have hc : (univ : Finset ι).card = d + 5 := by simp [hcard]
      rw [hc]
      exact_mod_cast hP)
  have hc : (univ : Finset ι).card = d + 5 := by simp [hcard]
  rw [hc] at h
  have h' : P.coeff (d + 4) =
      ∑ i, P.eval (domain i) / ∏ j ∈ univ.erase i, (domain i - domain j) := by
    have h1 : d + 5 - 1 = d + 4 := by omega
    rw [h1] at h
    exact h
  rw [h']
  apply Finset.sum_congr rfl
  intro i _
  rw [lam, div_eq_mul_inv, mul_comm]

include hcard in
lemma sum_lam_eval_eq_zero_of_degree_le {P : F[X]}
    (hP : P.degree ≤ ↑(d + 3)) :
    ∑ i, lam domain i * P.eval (domain i) = 0 := by
  rw [← coeff_top_eq_sum_lam hcard]
  · exact Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hP (by exact_mod_cast (by omega : d + 3 < d + 4)))
  · refine lt_of_le_of_lt hP ?_
    exact_mod_cast (by omega : d + 3 < d + 5)

lemma degree_le_of_coeff_eq_zero {P : F[X]} {n : ℕ}
    (hdeg : P.degree ≤ ↑(n + 1)) (hcoeff : P.coeff (n + 1) = 0) :
    P.degree ≤ ↑n := by
  rw [Polynomial.degree_le_iff_coeff_zero] at hdeg ⊢
  intro m hm
  by_cases hmn : m = n + 1
  · rw [hmn]; exact hcoeff
  · apply hdeg
    have hm' : n < m := by exact_mod_cast hm
    exact_mod_cast (by omega : n + 1 < m)

include hcard in
lemma exists_poly_of_sum_lam_eq_zero {g : ι → F}
    (h : ∑ i, lam domain i * g i = 0) :
    ∃ P : F[X], P.degree ≤ ↑(d + 3) ∧ ∀ i, P.eval (domain i) = g i := by
  classical
  refine ⟨Lagrange.interpolate univ domain g, ?_, fun i =>
    Lagrange.eval_interpolate_at_node g domain.injective.injOn (mem_univ i)⟩
  have hdeg : (Lagrange.interpolate univ domain g).degree < d + 5 := by
    have hlt := Lagrange.degree_interpolate_lt (s := univ) g
      domain.injective.injOn
    have hc : (univ : Finset ι).card = d + 5 := by simp [hcard]
    rw [hc] at hlt
    exact_mod_cast hlt
  have hcoeff : (Lagrange.interpolate univ domain g).coeff (d + 4) = 0 := by
    rw [coeff_top_eq_sum_lam hcard hdeg]
    have heval : ∀ i, (Lagrange.interpolate univ domain g).eval (domain i) =
        g i := fun i => Lagrange.eval_interpolate_at_node g
      domain.injective.injOn (mem_univ i)
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h
    rw [heval i]
  have hdeg4 : (Lagrange.interpolate univ domain g).degree ≤ ↑(d + 4) := by
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hdeg (by exact_mod_cast (by
        have hm' : d + 4 < m := by exact_mod_cast hm
        omega : d + 5 ≤ m)))
  have h1 : d + 4 = (d + 3) + 1 := by omega
  rw [h1] at hdeg4 hcoeff
  exact degree_le_of_coeff_eq_zero hdeg4 hcoeff

include hcard in
lemma witness_of_Lval_eq_zero {f : Fin 8 → ι → F}
    (hL : ∀ k m, m ≤ 3 → Lval domain f k m = 0) :
    ∃ W : Fin 8 → F[X], (∀ k, (W k).degree ≤ ↑d) ∧
      ∀ k i, (W k).eval (domain i) = f k i := by
  classical
  have key : ∀ k : Fin 8, ∃ Q : F[X], Q.degree ≤ ↑d ∧
      ∀ i, Q.eval (domain i) = f k i := by
    intro k
    set Q := Lagrange.interpolate univ domain (f k) with hQ
    have heval : ∀ i, Q.eval (domain i) = f k i := fun i =>
      Lagrange.eval_interpolate_at_node (f k) domain.injective.injOn (mem_univ i)
    have hdeg5 : Q.degree < d + 5 := by
      have hlt := Lagrange.degree_interpolate_lt (s := univ) (f k)
        domain.injective.injOn
      have hc : (univ : Finset ι).card = d + 5 := by simp [hcard]
      rw [hc] at hlt
      exact_mod_cast hlt
    have hdeg4 : Q.degree ≤ ↑(d + 4) := by
      rw [Polynomial.degree_le_iff_coeff_zero]
      intro m hm
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hdeg5 (by exact_mod_cast (by
          have hm' : d + 4 < m := by exact_mod_cast hm
          omega : d + 5 ≤ m)))
    have step : ∀ m : ℕ, m ≤ 3 → Q.degree ≤ ↑(d + 4 - m) →
        Q.degree ≤ ↑(d + 3 - m) := by
      intro m hm hdeg
      have hcoeff : Q.coeff (d + 4 - m) = 0 := by
        have htop : (X ^ m * Q).coeff (d + 4) =
            ∑ i, lam domain i * (X ^ m * Q).eval (domain i) := by
          apply coeff_top_eq_sum_lam hcard
          refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
          have hX : (X ^ m : F[X]).degree ≤ ↑m := Polynomial.degree_X_pow_le m
          have hsum : (X ^ m : F[X]).degree + Q.degree ≤ ↑(d + 4) := by
            calc (X ^ m : F[X]).degree + Q.degree
                ≤ ↑m + ↑(d + 4 - m) := add_le_add hX hdeg
              _ = ↑(d + 4) := by
                  rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega : m ≤ d + 4)]
          refine lt_of_le_of_lt hsum ?_
          exact_mod_cast (by omega : d + 4 < d + 5)
        have hsum_eq : ∑ i, lam domain i * (X ^ m * Q).eval (domain i) =
            Lval domain f k m := by
          rw [Lval]
          apply Finset.sum_congr rfl
          intro i _
          simp only [eval_mul, eval_pow, eval_X, heval i]
          ring
        have hcoeff_eq : (X ^ m * Q).coeff (d + 4) = Q.coeff (d + 4 - m) := by
          have h1 : d + 4 = (d + 4 - m) + m := by omega
          conv_lhs => rw [h1]
          exact Polynomial.coeff_X_pow_mul Q m (d + 4 - m)
        rw [← hcoeff_eq, htop, hsum_eq]
        exact hL k m hm
      have h1 : d + 4 - m = (d + 3 - m) + 1 := by omega
      rw [h1] at hdeg hcoeff
      exact degree_le_of_coeff_eq_zero hdeg hcoeff
    have h0 := step 0 (by norm_num) (by simpa using hdeg4)
    have h1 := step 1 (by norm_num) (by
      have : d + 3 - 0 = d + 4 - 1 := by omega
      rwa [this] at h0)
    have h2 := step 2 (by norm_num) (by
      have : d + 3 - 1 = d + 4 - 2 := by omega
      rwa [this] at h1)
    have h3 := step 3 (by norm_num) (by
      have : d + 3 - 2 = d + 4 - 3 := by omega
      rwa [this] at h2)
    refine ⟨Q, ?_, heval⟩
    have : d + 3 - 3 = d := by omega
    rwa [this] at h3
  choose W hWdeg hWeval using key
  exact ⟨W, hWdeg, hWeval⟩

include hcard in
lemma Fform_eq_zero_of_exceptional {c : Fin 3 → F × F × F}
    {f : Fin (2 ^ 3) → ι → F}
    (h : ReedSolomon.IsFoldingExceptional domain d (d + 2) 3 c f) :
    Fform (Lval domain f) (uOf c) = 0 := by
  obtain ⟨P, hPdeg, S, hS, hScard, -⟩ := h
  have hSuniv : S = univ := by
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ S
    rw [hcard] at hle ⊢
    omega
  have hP3 : P.degree ≤ ↑(d + 3) := by
    have : d + 3 = d + 3 := rfl
    exact hPdeg
  rw [← sum_lam_gval domain f (uOf c)]
  have heq : ∑ i, lam domain i * gval (fun k => f k i) (uOf c) (domain i) =
      ∑ i, lam domain i * P.eval (domain i) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [← foldWords_eq_gval]
    exact (hS i (by rw [hSuniv]; exact mem_univ i)).symm
  rw [heq]
  exact sum_lam_eval_eq_zero_of_degree_le hcard hP3

include hcard in
lemma not_exceptional_of_Lval_eq_zero {f : Fin (2 ^ 3) → ι → F}
    (hL : ∀ k m, m ≤ 3 → Lval domain f k m = 0)
    (c : Fin 3 → F × F × F) :
    ¬ ReedSolomon.IsFoldingExceptional domain d (d + 2) 3 c f := by
  classical
  rintro ⟨P, hPdeg, S, hS, hScard, hno⟩
  apply hno
  have hSuniv : S = univ := by
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ S
    rw [hcard] at hle ⊢
    omega
  obtain ⟨W, hWdeg, hWeval⟩ := witness_of_Lval_eq_zero hcard hL
  refine ⟨W, hWdeg, ?_, ?_⟩
  · apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := univ)
      (v := domain) domain.injective.injOn
    · have hdeg := foldPolynomials_degree_le 3 d c W hWdeg
      have hc : (univ : Finset ι).card = d + 5 := by simp [hcard]
      rw [hc]
      refine lt_of_le_of_lt hdeg ?_
      exact_mod_cast (by omega : d + 3 < d + 5)
    · have hc : (univ : Finset ι).card = d + 5 := by simp [hcard]
      rw [hc]
      refine lt_of_le_of_lt hPdeg ?_
      exact_mod_cast (by omega : d + 3 < d + 5)
    · intro i _
      rw [foldPolynomials_eval_eq_gval, hS i (by rw [hSuniv]; exact mem_univ i),
        foldWords_eq_gval]
      congr 1
      funext k
      exact hWeval k i
  · refine le_trans (Finset.card_le_card (t := (∅ : Finset ι)) ?_) (by simp)
    intro i hi
    rw [mem_filter] at hi
    obtain ⟨k, hk⟩ := hi.2
    exact (hk (hWeval k i)).elim

end Characterization


section Attainment

variable {domain : ι ↪ F} {d : ℕ} (hcard : Fintype.card ι = d + 5)

include hcard in
lemma Lval_attain (k : Fin 8) {m : ℕ} (hm : m ≤ 3) :
    Lval domain (fun _ i => (domain i) ^ (d + 1)) k m =
      if m = 3 then 1 else 0 := by
  have htop : (X ^ (m + d + 1) : F[X]).coeff (d + 4) =
      ∑ i, lam domain i * (X ^ (m + d + 1) : F[X]).eval (domain i) := by
    apply coeff_top_eq_sum_lam hcard
    refine lt_of_le_of_lt (Polynomial.degree_X_pow_le _) ?_
    exact_mod_cast (by omega : m + d + 1 < d + 5)
  have hsum : ∑ i, lam domain i * (X ^ (m + d + 1) : F[X]).eval (domain i) =
      Lval domain (fun _ i => (domain i) ^ (d + 1)) k m := by
    rw [Lval]
    apply Finset.sum_congr rfl
    intro i _
    simp only [eval_pow, eval_X]
    ring
  rw [← hsum, ← htop, Polynomial.coeff_X_pow]
  by_cases hm3 : m = 3
  · rw [if_pos hm3, if_pos (by omega : d + 4 = m + d + 1)]
  · rw [if_neg hm3, if_neg (by omega : ¬ d + 4 = m + d + 1)]

include hcard in
lemma Fform_attain (c : Fin 3 → F × F × F) :
    Fform (Lval domain (fun _ i => (domain i) ^ (d + 1))) (uOf c) =
      (∏ j, (c j).2.2) * ∏ j, (1 + (c j).1) := by
  classical
  rw [Fform_eq_sum_piece]
  have hterm : ∀ k : Fin 8, (∑ B, ∑ U,
        if validTriple k B U then
          Lval domain (fun _ i => (domain i) ^ (d + 1)) k #B *
            ∏ j, piece k B U (uOf c) j else 0) =
      (∏ j, (c j).2.2) * ∏ j, (if bit k j then (c j).1 else 1) := by
    intro k
    rw [Finset.sum_eq_single univ]
    · rw [Finset.sum_eq_single ∅]
      · rw [if_pos (by simp [validTriple])]
        have hBcard : #(univ : Finset (Fin 3)) = 3 := by simp
        rw [hBcard, Lval_attain hcard k (by norm_num : 3 ≤ 3), if_pos rfl,
          one_mul]
        rw [Finset.prod_congr rfl (g := fun j =>
          (c j).2.2 * (if bit k j then (c j).1 else 1)) (fun j _ => by
            by_cases hbit : bit k j
            · simp [piece, hbit, uOf_idx_zero, uOf_idx_two]
              ring
            · simp [piece, hbit, uOf_idx_two]),
          Finset.prod_mul_distrib]
      · intro U _ hU
        by_cases hv : validTriple k univ U
        · exfalso
          apply hU
          apply Finset.eq_empty_of_forall_notMem
          intro j hjU
          exact (hv j hjU).2 (mem_univ j)
        · rw [if_neg hv]
      · simp
    · intro B _ hB
      apply Finset.sum_eq_zero
      intro U _
      by_cases hv : validTriple k B U
      · rw [if_pos hv]
        have hBcard : #B ≤ 3 := by
          calc #B ≤ #(univ : Finset (Fin 3)) :=
                Finset.card_le_card (Finset.subset_univ B)
            _ = 3 := by simp
        have hBne : #B ≠ 3 := by
          intro h3
          apply hB
          apply Finset.eq_univ_of_card
          simp [h3]
        rw [Lval_attain hcard k hBcard, if_neg hBne, zero_mul]
      · rw [if_neg hv]
    · simp
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum]
  congr 1
  simp [Fin.prod_univ_three, bit, Finset.sum_fin_eq_sum_range,
    Finset.sum_range_succ]
  ring

include hcard in
lemma exceptional_attain_iff {c : Fin 3 → F × F × F} :
    ReedSolomon.IsFoldingExceptional domain d (d + 2) 3 c
        (fun _ i => (domain i) ^ (d + 1)) ↔
      Fform (Lval domain (fun _ i => (domain i) ^ (d + 1))) (uOf c) = 0 := by
  classical
  constructor
  · intro h
    exact Fform_eq_zero_of_exceptional hcard h
  · intro hF
    have hsum : ∑ i, lam domain i *
        gval (fun k => (domain i) ^ (d + 1)) (uOf c) (domain i) = 0 := by
      rw [sum_lam_gval]
      exact hF
    obtain ⟨P, hPdeg, hPeval⟩ := exists_poly_of_sum_lam_eq_zero hcard hsum
    refine ⟨P, hPdeg, univ, ?_, by simp [hcard], ?_⟩
    · intro i _
      rw [hPeval i, foldWords_eq_gval]
    · rintro ⟨W, hWdeg, -, hloss⟩
      set Lset : Finset ι :=
        {i ∈ univ | ∃ k, (W k).eval (domain i) ≠ (domain i) ^ (d + 1)} with hLset
      have hTcard : d + 2 ≤ #(univ \ Lset) := by
        rw [Finset.card_sdiff]
        simp only [card_univ, hcard, Finset.inter_univ]
        have : Lset.card ≤ 3 := hloss
        omega
      have hagree : ∀ i ∈ univ \ Lset,
          (W 0).eval (domain i) = (domain i) ^ (d + 1) := by
        intro i hi
        rw [mem_sdiff] at hi
        by_contra hne
        exact hi.2 (by
          rw [hLset]
          exact mem_filter.mpr ⟨mem_univ i, 0, hne⟩)
      set R : F[X] := X ^ (d + 1) - W 0 with hR
      have hRne : R ≠ 0 := by
        intro hR0
        have hcoeff : R.coeff (d + 1) = 1 := by
          rw [hR, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            if_pos rfl]
          have hW0 : (W 0).coeff (d + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_le_of_lt (hWdeg 0)
                (by exact_mod_cast (by omega : d < d + 1)))
          rw [hW0, sub_zero]
        rw [hR0] at hcoeff
        simp at hcoeff
      have hnatdeg : R.natDegree ≤ d + 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        apply max_le
        · simp [Polynomial.natDegree_X_pow]
        · exact le_trans (Polynomial.natDegree_le_of_degree_le (hWdeg 0))
            (by omega)
      have himage_card : #((univ \ Lset).image domain) = #(univ \ Lset) :=
        Finset.card_image_of_injective _ domain.injective
      have hR0 : R = 0 := by
        apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (s := (univ \ Lset).image domain)
        · intro y hy
          simp only [mem_image] at hy
          obtain ⟨i, hi, rfl⟩ := hy
          simp [hR, hagree i hi]
        · omega
      exact hRne hR0

end Attainment

/-- Equivalence between challenges and functions on `Fin 9`. -/
def challengeEquiv9 (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (Fin 3 → F × F × F) ≃ (Fin 9 → F) where
  toFun := uOf
  invFun u j := (u (idx j 0), u (idx j 1), u (idx j 2))
  left_inv c := by
    funext j
    show ((uOf c) (idx j 0), (uOf c) (idx j 1), (uOf c) (idx j 2)) = c j
    rw [uOf_idx_zero, uOf_idx_one, uOf_idx_two]
  right_inv u := by
    funext i
    fin_cases i <;> rfl

lemma card_challenges : Fintype.card (Fin 3 → F × F × F) = Fintype.card F ^ 9 := by
  simp [Fintype.card_prod, Fintype.card_fun]
  ring

section Counting

variable {domain : ι ↪ F} {d : ℕ} (hcard : Fintype.card ι = d + 5)

include hcard in
open Classical in
lemma card_bad_le (f : Fin (2 ^ 3) → ι → F) :
    #(univ.filter fun c : Fin 3 → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain d (d + 2) 3 c f) ≤
      Fintype.card F ^ 9 -
        Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6 := by
  classical
  by_cases hL : ∃ k m, m ≤ 3 ∧ Lval domain f k m ≠ 0
  · have hgood_u : Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6 ≤
        #(univ.filter fun u : Fin 9 → F => Fform (Lval domain f) u ≠ 0) :=
      count_Fform_ge hL
    have hgood_c : Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6 ≤
        #(univ.filter fun c : Fin 3 → F × F × F =>
          Fform (Lval domain f) (uOf c) ≠ 0) := by
      have heq := card_filter_eq_of_equiv (challengeEquiv9 F)
        (fun u : Fin 9 → F => Fform (Lval domain f) u ≠ 0)
      rw [heq] at hgood_u
      exact hgood_u
    have hbad_le : #(univ.filter fun c : Fin 3 → F × F × F =>
          ReedSolomon.IsFoldingExceptional domain d (d + 2) 3 c f) ≤
        #(univ.filter fun c : Fin 3 → F × F × F =>
          ¬ Fform (Lval domain f) (uOf c) ≠ 0) := by
      apply Finset.card_le_card
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      rw [not_not]
      exact Fform_eq_zero_of_exceptional hcard hc
    have hsplit := Finset.card_filter_add_card_filter_not
      (fun c : Fin 3 → F × F × F => Fform (Lval domain f) (uOf c) ≠ 0)
      (s := univ)
    have htotal : (univ : Finset (Fin 3 → F × F × F)).card =
        Fintype.card F ^ 9 := by
      rw [card_univ, card_challenges]
    rw [htotal] at hsplit
    have hgood_le_total : Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6 ≤
        Fintype.card F ^ 9 := by
      calc Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6
          ≤ Fintype.card F ^ 3 * Fintype.card F ^ 6 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 6)
        _ = Fintype.card F ^ 9 := by ring
    omega
  · have hL0 : ∀ k m, m ≤ 3 → Lval domain f k m = 0 := by
      intro k m hm
      by_contra hk
      exact hL ⟨k, m, hm, hk⟩
    have hempty : (univ.filter fun c : Fin 3 → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain d (d + 2) 3 c f) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      exact not_exceptional_of_Lval_eq_zero hcard hL0 c hc
    rw [hempty]
    simp

lemma card_filter_forall_ne (a : F) :
    #(univ.filter fun v : Fin 3 → F => ∀ j, v j ≠ a) =
      (Fintype.card F - 1) ^ 3 := by
  classical
  have hset : (univ.filter fun v : Fin 3 → F => ∀ j, v j ≠ a) =
      Fintype.piFinset (fun _ : Fin 3 => univ \ {a}) := by
    ext v
    simp [Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset]
  simp [Finset.card_sdiff]

include hcard in
open Classical in
lemma card_bad_attain :
    #(univ.filter fun c : Fin 3 → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain d (d + 2) 3 c
          (fun _ i => (domain i) ^ (d + 1))) =
      Fintype.card F ^ 9 -
        Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6 := by
  classical
  have hgood : #(univ.filter fun c : Fin 3 → F × F × F =>
        Fform (Lval domain (fun _ i => (domain i) ^ (d + 1))) (uOf c) ≠ 0) =
      Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6 := by
    let e : ((Fin 3 → F) × (Fin 3 → F) × (Fin 3 → F)) ≃
        (Fin 3 → F × F × F) :=
      { toFun := fun w j => (w.2.2 j, w.1 j, w.2.1 j)
        invFun := fun c => (fun j => (c j).2.1, fun j => (c j).2.2,
          fun j => (c j).1)
        left_inv := fun w => by
          obtain ⟨a, b, t⟩ := w
          rfl
        right_inv := fun c => by funext j; simp }
    rw [card_filter_eq_of_equiv e]
    have hset : (univ.filter fun w : (Fin 3 → F) × (Fin 3 → F) × (Fin 3 → F) =>
          Fform (Lval domain (fun _ i => (domain i) ^ (d + 1)))
            (uOf (e w)) ≠ 0) =
        univ ×ˢ (univ.filter fun v : Fin 3 → F => ∀ j, v j ≠ 0) ×ˢ
          (univ.filter fun v : Fin 3 → F => ∀ j, v j ≠ -1) := by
      ext w
      obtain ⟨a, b, t⟩ := w
      have he : e (a, b, t) = fun j => (t j, a j, b j) := rfl
      simp only [mem_filter, mem_univ, true_and, mem_product]
      rw [he, Fform_attain hcard]
      constructor
      · intro h
        rw [mul_ne_zero_iff] at h
        constructor
        · intro j
          exact (Finset.prod_ne_zero_iff.mp h.1) j (mem_univ j)
        · intro j hj
          apply (Finset.prod_ne_zero_iff.mp h.2) j (mem_univ j)
          rw [hj]
          ring
      · rintro ⟨hb, ht⟩
        apply mul_ne_zero
        · exact Finset.prod_ne_zero_iff.mpr
            (fun j _ => hb j)
        · apply Finset.prod_ne_zero_iff.mpr
          intro j _
          intro h1t
          apply ht j
          linear_combination h1t
    rw [hset, Finset.card_product, Finset.card_product, card_univ,
      card_filter_forall_ne, card_filter_forall_ne]
    simp [Fintype.card_fun]
    ring
  have hbad_eq : #(univ.filter fun c : Fin 3 → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain d (d + 2) 3 c
          (fun _ i => (domain i) ^ (d + 1))) =
      #(univ.filter fun c : Fin 3 → F × F × F =>
        ¬ Fform (Lval domain (fun _ i => (domain i) ^ (d + 1)))
          (uOf c) ≠ 0) := by
    congr 1
    apply Finset.filter_congr
    intro c _
    simp only [mem_filter, mem_univ, true_and, not_not]
    exact exceptional_attain_iff hcard
  rw [hbad_eq]
  have hsplit := Finset.card_filter_add_card_filter_not
    (fun c : Fin 3 → F × F × F =>
      Fform (Lval domain (fun _ i => (domain i) ^ (d + 1))) (uOf c) ≠ 0)
    (s := univ)
  have htotal : (univ : Finset (Fin 3 → F × F × F)).card =
      Fintype.card F ^ 9 := by
    rw [card_univ, card_challenges]
  rw [htotal, hgood] at hsplit
  have hgood_le_total : Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6 ≤
      Fintype.card F ^ 9 := by
    calc Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6
        ≤ Fintype.card F ^ 3 * Fintype.card F ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 6)
      _ = Fintype.card F ^ 9 := by ring
  omega

end Counting

/-- Exact folding error for the family `r = 3`, `n = d + 5`, `A = d + 2`,
for every `d`. -/
theorem result : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ι : Type) [Fintype ι] (domain : ι ↪ F) (d : ℕ),
    Fintype.card ι = d + 5 →
    ReedSolomon.foldingMcaError domain 3 d (d + 2) =
      ENNReal.ofReal (1 - ((Fintype.card F : ℝ) - 1) ^ 6 /
        (Fintype.card F : ℝ) ^ 6) := by
  intro F _ _ _ ι _ domain d hcard
  classical
  have hq : 5 ≤ Fintype.card F := by
    have h := Fintype.card_le_of_injective domain domain.injective
    rw [hcard] at h
    omega
  have hqR : (0 : ℝ) < Fintype.card F := by
    have : 0 < Fintype.card F := by omega
    exact_mod_cast this
  have hle_nat : Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6 ≤
      Fintype.card F ^ 9 := by
    calc Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6
        ≤ Fintype.card F ^ 3 * Fintype.card F ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 6)
      _ = Fintype.card F ^ 9 := by ring
  have hcast : ((Fintype.card F ^ 9 -
        Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6 : ℕ) : ℝ) =
      (Fintype.card F : ℝ) ^ 9 -
        (Fintype.card F : ℝ) ^ 3 * ((Fintype.card F : ℝ) - 1) ^ 6 := by
    simp only [Nat.cast_sub hle_nat, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
  have hratio : ∀ n : ℕ, n ≤ Fintype.card F ^ 9 -
        Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 6 →
      (n : ℝ) / (Fintype.card F : ℝ) ^ 9 ≤
        1 - ((Fintype.card F : ℝ) - 1) ^ 6 / (Fintype.card F : ℝ) ^ 6 := by
    intro n hn
    have hnR : (n : ℝ) ≤ (Fintype.card F : ℝ) ^ 9 -
        (Fintype.card F : ℝ) ^ 3 * ((Fintype.card F : ℝ) - 1) ^ 6 := by
      rw [← hcast]
      exact_mod_cast hn
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Fintype.card F : ℝ) ^ 9)]
    have heq : (1 - ((Fintype.card F : ℝ) - 1) ^ 6 /
        (Fintype.card F : ℝ) ^ 6) * (Fintype.card F : ℝ) ^ 9 =
        (Fintype.card F : ℝ) ^ 9 -
          (Fintype.card F : ℝ) ^ 3 * ((Fintype.card F : ℝ) - 1) ^ 6 := by
      field_simp
    rw [heq]
    exact hnR
  apply le_antisymm
  · unfold ReedSolomon.foldingMcaError
    apply iSup_le
    intro f
    apply ENNReal.ofReal_le_ofReal
    have hbad := card_bad_le hcard (domain := domain) f
    have h := hratio _ hbad
    have h9 : (3 * 3 : ℕ) = 9 := rfl
    rw [h9]
    exact h
  · have hle := ReedSolomon.le_foldingMcaError domain 3 d (d + 2)
      (fun _ i => (domain i) ^ (d + 1))
    refine le_trans ?_ hle
    apply ENNReal.ofReal_le_ofReal
    have hbad := card_bad_attain hcard (domain := domain) (d := d)
    have heq : ((#(univ.filter fun c : Fin 3 → F × F × F =>
          ReedSolomon.IsFoldingExceptional domain d (d + 2) 3 c
            (fun _ i => (domain i) ^ (d + 1))) : ℝ) /
        (Fintype.card F : ℝ) ^ (3 * 3)) =
        1 - ((Fintype.card F : ℝ) - 1) ^ 6 / (Fintype.card F : ℝ) ^ 6 := by
      rw [hbad, hcast]
      field_simp
      ring
    rw [heq]

end FoldR3
