import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Folding
import Mathlib.Tactic

open Finset Polynomial

namespace FoldGenR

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


variable {r : ℕ}

/-- Variable index: round `j`, component `s` (`0 = θ`, `1 = α`, `2 = β`). -/
def idx (j : Fin r) (s : Fin 3) : Fin (r * 3) :=
  finProdFinEquiv (j, s)

lemma idx_val (j : Fin r) (s : Fin 3) : (idx j s).val = s.val + 3 * j.val := rfl

/-- Bit `j` of the row index `k : Fin (2 ^ r)`. -/
def bit (k : Fin (2 ^ r)) (j : Fin r) : Prop := (k.val / 2 ^ j.val) % 2 = 1

instance (k : Fin (2 ^ r)) (j : Fin r) : Decidable (bit k j) := by
  unfold bit
  infer_instance

lemma bit_iff_testBit (k : Fin (2 ^ r)) (j : Fin r) :
    bit k j ↔ Nat.testBit k.val j.val = true := by
  simp [bit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]

lemma fin_ext_bit {k k' : Fin (2 ^ r)} (h : ∀ j, bit k j ↔ bit k' j) : k = k' := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < r
  · have := h ⟨i, hi⟩
    rw [bit_iff_testBit, bit_iff_testBit] at this
    cases h1 : Nat.testBit k.val i <;> cases h2 : Nat.testBit k'.val i <;>
      simp_all
  · have h1 : Nat.testBit k.val i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le k.isLt
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : Nat.testBit k'.val i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le k'.isLt
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1, h2]

/-- Rows of `2^(r+1)` as pairs (higher bits, lowest bit). -/
def rowEquiv (r : ℕ) : Fin (2 ^ r) × Bool ≃ Fin (2 ^ (r + 1)) where
  toFun p := ⟨2 * p.1.val + (if p.2 then 1 else 0), by
    have h := p.1.isLt
    rw [pow_succ]
    cases p.2 <;> simp <;> omega⟩
  invFun k := (⟨k.val / 2, by
    have h := k.isLt
    have h2 : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
    omega⟩, decide (k.val % 2 = 1))
  left_inv p := by
    obtain ⟨i, b⟩ := p
    cases b <;> simp only [Prod.ext_iff, Fin.ext_iff, Bool.false_eq_true,
      ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq] <;> omega
  right_inv k := by
    apply Fin.ext
    simp only
    have h := Nat.div_add_mod k.val 2
    have h2 : k.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases hm : k.val % 2 = 1 <;> simp [hm] <;> omega

lemma rowEquiv_val (i : Fin (2 ^ r)) (b : Bool) :
    (rowEquiv r (i, b)).val = 2 * i.val + (if b then 1 else 0) := rfl

lemma bit_rowEquiv_zero (i : Fin (2 ^ r)) (b : Bool) :
    bit (rowEquiv r (i, b)) 0 ↔ b = true := by
  cases b <;> simp [bit, rowEquiv_val]

lemma bit_rowEquiv_succ (i : Fin (2 ^ r)) (b : Bool) (j : Fin r) :
    bit (rowEquiv r (i, b)) j.succ ↔ bit i j := by
  rw [bit_iff_testBit, bit_iff_testBit]
  have hval : (rowEquiv r (i, b)).val / 2 = i.val := by
    rw [rowEquiv_val]
    cases b <;> simp <;> omega
  have hsucc : (j.succ).val = j.val + 1 := rfl
  rw [hsucc, Nat.testBit_succ, hval]

/-- Rounds contributing an `α` variable to the monomial `(k, B, U)`. -/
def Aset (k : Fin (2 ^ r)) (B U : Finset (Fin r)) : Finset (Fin r) :=
  univ.filter fun j => j ∉ B ∧ (¬ bit k j ∨ j ∈ U)

/-- Rounds contributing a `θ` variable to the monomial `(k, B, U)`. -/
def Tset (k : Fin (2 ^ r)) (B U : Finset (Fin r)) : Finset (Fin r) :=
  univ.filter fun j => bit k j ∧ (j ∈ B ∨ j ∈ U)

/-- Monomial index set of the term `(k, B, U)`: `B` = rounds choosing the
`β x` part, `U` = rounds choosing the `θ α` part. -/
def Sset (k : Fin (2 ^ r)) (B U : Finset (Fin r)) : Finset (Fin (r * 3)) :=
  (B.image fun j => idx j 2) ∪ ((Aset k B U).image fun j => idx j 1) ∪
    ((Tset k B U).image fun j => idx j 0)

def validTriple (k : Fin (2 ^ r)) (B U : Finset (Fin r)) : Prop :=
  ∀ j ∈ U, bit k j ∧ j ∉ B

instance (k : Fin (2 ^ r)) (B U : Finset (Fin r)) : Decidable (validTriple k B U) := by
  unfold validTriple
  infer_instance

lemma mem_Sset_beta {k : Fin (2 ^ r)} {B U : Finset (Fin r)} {j : Fin r} :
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

lemma mem_Sset_alpha {k : Fin (2 ^ r)} {B U : Finset (Fin r)} {j : Fin r} :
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

lemma mem_Sset_theta {k : Fin (2 ^ r)} {B U : Finset (Fin r)} {j : Fin r} :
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

lemma Sset_injective {k k' : Fin (2 ^ r)} {B B' U U' : Finset (Fin r)}
    (hv : validTriple k B U) (hv' : validTriple k' B' U')
    (h : Sset k B U = Sset k' B' U') : k = k' ∧ B = B' ∧ U = U' := by
  have hB : B = B' := by
    ext j
    rw [← mem_Sset_beta (k := k) (B := B) (U := U),
      ← mem_Sset_beta (k := k') (B := B') (U := U'), h]
  have hU : U = U' := by
    ext j
    have hdecode : ∀ (k : Fin (2 ^ r)) (B U : Finset (Fin r)),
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
    apply fin_ext_bit
    intro j
    have hdecode : ∀ (k : Fin (2 ^ r)) (B U : Finset (Fin r)),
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

lemma card_Sset_le (k : Fin (2 ^ r)) (B U : Finset (Fin r)) : #(Sset k B U) ≤ 2 * r := by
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
  have h2 : #B + #(Aset k B U) ≤ r := by
    have hdisj : Disjoint B (Aset k B U) := by
      rw [Finset.disjoint_left]
      intro j hjB hjA
      simp only [Aset, mem_filter, mem_univ, true_and] at hjA
      exact hjA.1 hjB
    have hcard := Finset.card_union_of_disjoint hdisj
    have hle : #(B ∪ Aset k B U) ≤ r := by
      calc #(B ∪ Aset k B U) ≤ #(univ : Finset (Fin r)) :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = r := by simp
    omega
  have h3 : #(Tset k B U) ≤ r := by
    calc #(Tset k B U) ≤ #(univ : Finset (Fin r)) :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = r := by simp
  omega

/-- Coefficient of the monomial `S` in the divided-difference form. -/
def coeff (L : Fin (2 ^ r) → ℕ → F) (S : Finset (Fin (r * 3))) : F :=
  ∑ k, ∑ B, ∑ U, if validTriple k B U ∧ Sset k B U = S then L k #B else 0

lemma coeff_eq_zero_of_card_gt {L : Fin (2 ^ r) → ℕ → F} {S : Finset (Fin (r * 3))}
    (hS : 2 * r < #S) : coeff L S = 0 := by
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

lemma coeff_ne_zero {L : Fin (2 ^ r) → ℕ → F} {k : Fin (2 ^ r)} {m : ℕ}
    (hm : m ≤ r) (hL : L k m ≠ 0) : ∃ S, coeff L S ≠ 0 := by
  obtain ⟨B, -, hBcard⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin r))) (n := m) (by simp; omega)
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
def Fform (L : Fin (2 ^ r) → ℕ → F) (u : Fin (r * 3) → F) : F := mlForm (coeff L) u

lemma count_Fform_ge {L : Fin (2 ^ r) → ℕ → F}
    (hL : ∃ k m, m ≤ r ∧ L k m ≠ 0) :
    Fintype.card F ^ r * (Fintype.card F - 1) ^ (2 * r) ≤
      #(univ.filter fun u : Fin (r * 3) → F => Fform L u ≠ 0) := by
  obtain ⟨k, m, hm, hkm⟩ := hL
  have h := count_mlForm_ge (coeff L)
    (fun S hS => coeff_eq_zero_of_card_gt hS)
    (coeff_ne_zero hm hkm) (by omega : 2 * r ≤ r * 3)
  have heq : (Fintype.card F - 1) ^ (2 * r) *
        Fintype.card F ^ (r * 3 - 2 * r) =
      Fintype.card F ^ r * (Fintype.card F - 1) ^ (2 * r) := by
    have : r * 3 - 2 * r = r := by omega
    rw [this, mul_comm]
  rw [heq] at h
  exact h

/-- One round's chosen piece of the factor, as a monomial in `u`. -/
def piece (k : Fin (2 ^ r)) (B U : Finset (Fin r)) (u : Fin (r * 3) → F) (j : Fin r) : F :=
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

lemma prod_Sset_eq_prod_piece {k : Fin (2 ^ r)} {B U : Finset (Fin r)}
    (hv : validTriple k B U) (u : Fin (r * 3) → F) :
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
  have hinj : ∀ s : Fin 3, ∀ a ∈ (univ : Finset (Fin r)),
      ∀ b ∈ (univ : Finset (Fin r)), idx a s = idx b s → a = b := by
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
  have hpiece : ∀ j : Fin r, piece k B U u j =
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

lemma Fform_eq_sum_piece (L : Fin (2 ^ r) → ℕ → F) (u : Fin (r * 3) → F) :
    Fform L u = ∑ k, ∑ B, ∑ U,
      if validTriple k B U then L k #B * ∏ j, piece k B U u j else 0 := by
  classical
  have step1 : Fform L u = ∑ k, ∑ B, ∑ U,
      if validTriple k B U then L k #B * ∏ i ∈ Sset k B U, u i else 0 := by
    rw [Fform, mlForm]
    have hexpand : ∀ S : Finset (Fin (r * 3)), coeff L S * ∏ i ∈ S, u i =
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

/-- Challenge variables of `c` as a function on `Fin (r * 3)`. -/
def uOf (c : Fin r → F × F × F) : Fin (r * 3) → F :=
  fun i =>
    let p := finProdFinEquiv.symm i
    if p.2 = 0 then (c p.1).1
    else if p.2 = 1 then (c p.1).2.1
    else (c p.1).2.2

lemma uOf_idx_zero (c : Fin r → F × F × F) (j : Fin r) :
    uOf c (idx j 0) = (c j).1 := by
  simp [uOf, idx]

lemma uOf_idx_one (c : Fin r → F × F × F) (j : Fin r) :
    uOf c (idx j 1) = (c j).2.1 := by
  simp [uOf, idx]

lemma uOf_idx_two (c : Fin r → F × F × F) (j : Fin r) :
    uOf c (idx j 2) = (c j).2.2 := by
  simp [uOf, idx]

/-- Round factor for row `k`, round `j`, at abscissa `x`. -/
def factor (k : Fin (2 ^ r)) (u : Fin (r * 3) → F) (x : F) (j : Fin r) : F :=
  if bit k j then 1 + u (idx j 0) * (u (idx j 1) + u (idx j 2) * x)
  else u (idx j 1) + u (idx j 2) * x

/-- Folded value at a point with column `col` and abscissa `x`. -/
def gval (col : Fin (2 ^ r) → F) (u : Fin (r * 3) → F) (x : F) : F :=
  ∑ k, (∏ j, factor k u x j) * col k

/-- Round factor in terms of the challenge tuple directly. -/
def factorC (k : Fin (2 ^ r)) (c : Fin r → F × F × F) (x : F) (j : Fin r) : F :=
  if bit k j then 1 + (c j).1 * ((c j).2.1 + (c j).2.2 * x)
  else (c j).2.1 + (c j).2.2 * x

/-- Folded value in terms of the challenge tuple directly. -/
def gvalC (col : Fin (2 ^ r) → F) (c : Fin r → F × F × F) (x : F) : F :=
  ∑ k, (∏ j, factorC k c x j) * col k

lemma gvalC_eq_gval (col : Fin (2 ^ r) → F) (c : Fin r → F × F × F) (x : F) :
    gvalC col c x = gval col (uOf c) x := by
  rw [gvalC, gval]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases hbit : bit k j <;>
    simp [factorC, factor, hbit, uOf_idx_zero, uOf_idx_one, uOf_idx_two]

/-- One folding round on columns, in the `gvalC` normal form. -/
lemma gvalC_succ (col : Fin (2 ^ (r + 1)) → F) (c : Fin (r + 1) → F × F × F)
    (x : F) :
    gvalC col c x =
      gvalC (fun i => col (rowEquiv r (i, true)) +
        ((c 0).2.1 + (c 0).2.2 * x) *
          (col (rowEquiv r (i, false)) + (c 0).1 * col (rowEquiv r (i, true))))
        (Fin.tail c) x := by
  classical
  rw [gvalC, ← Equiv.sum_comp (rowEquiv r)
    (fun k => (∏ j, factorC k c x j) * col k)]
  rw [Fintype.sum_prod_type, gvalC]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  have hprod : ∀ b : Bool,
      (∏ j, factorC (rowEquiv r (i, b)) c x j) =
        (if b then 1 + (c 0).1 * ((c 0).2.1 + (c 0).2.2 * x)
         else (c 0).2.1 + (c 0).2.2 * x) *
          ∏ j, factorC i (Fin.tail c) x j := by
    intro b
    rw [Fin.prod_univ_succ]
    congr 1
    · cases b <;>
        simp [factorC, bit_rowEquiv_zero]
    · apply Finset.prod_congr rfl
      intro j _
      by_cases hbit : bit i j
      · have hbit' : bit (rowEquiv r (i, b)) j.succ :=
          (bit_rowEquiv_succ i b j).mpr hbit
        simp [factorC, hbit, hbit', Fin.tail]
      · have hbit' : ¬ bit (rowEquiv r (i, b)) j.succ := by
          rw [bit_rowEquiv_succ]
          exact hbit
        simp [factorC, hbit, hbit', Fin.tail]
  rw [hprod false, hprod true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

lemma foldWords_eq_gval : ∀ (r : ℕ) (domain : ι ↪ F)
    (c : Fin r → F × F × F) (f : Fin (2 ^ r) → ι → F) (i : ι),
    ReedSolomon.foldWords domain r c f i =
      gval (fun k => f k i) (uOf c) (domain i) := by
  intro r
  induction r with
  | zero =>
    intro domain c f i
    rw [← gvalC_eq_gval]
    simp [ReedSolomon.foldWords, ReedSolomon.foldRows, gvalC]
  | succ r ih =>
    intro domain c f i
    rw [← gvalC_eq_gval, gvalC_succ]
    have hfold : ReedSolomon.foldWords domain (r + 1) c f i =
        ReedSolomon.foldWords domain r (Fin.tail c)
          (ReedSolomon.foldRoundWords domain (c 0) f) i := rfl
    rw [hfold, ih, ← gvalC_eq_gval]
    refine congrArg (fun col => gvalC col (Fin.tail c) (domain i)) ?_
    funext k
    simp only [ReedSolomon.foldRoundWords, ReedSolomon.equalDegreeWord,
      Fin.evens, Fin.odds, rowEquiv, Equiv.coe_fn_mk, Bool.false_eq_true,
      ↓reduceIte,
      add_zero]
    rfl

lemma foldPolynomials_eval_eq_gval : ∀ (r : ℕ) (c : Fin r → F × F × F)
    (W : Fin (2 ^ r) → F[X]) (x : F),
    (ReedSolomon.foldPolynomials r c W).eval x =
      gval (fun k => (W k).eval x) (uOf c) x := by
  intro r
  induction r with
  | zero =>
    intro c W x
    rw [← gvalC_eq_gval]
    simp [ReedSolomon.foldPolynomials, ReedSolomon.foldRows, gvalC]
  | succ r ih =>
    intro c W x
    rw [← gvalC_eq_gval, gvalC_succ]
    have hfold : ReedSolomon.foldPolynomials (r + 1) c W =
        ReedSolomon.foldPolynomials r (Fin.tail c)
          (ReedSolomon.foldRoundPolynomials (c 0) W) := rfl
    rw [hfold, ih, ← gvalC_eq_gval]
    refine congrArg (fun col => gvalC col (Fin.tail c) x) ?_
    funext k
    simp only [ReedSolomon.foldRoundPolynomials,
      ReedSolomon.affineMultiplier, Fin.evens, Fin.odds, rowEquiv,
      Equiv.coe_fn_mk,
      Bool.false_eq_true, ↓reduceIte, add_zero, eval_add, eval_mul,
      eval_C, eval_X]
    congr 1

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
def piece1 (k : Fin (2 ^ r)) (u : Fin (r * 3) → F) (j : Fin r) (b w : Bool) : F :=
  if w ∧ (¬ bit k j ∨ b) then 0
  else if b then (if bit k j then u (idx j 0) * u (idx j 2) else u (idx j 2))
  else if w then u (idx j 0) * u (idx j 1)
  else if bit k j then 1 else u (idx j 1)

lemma piece_eq_piece1 (k : Fin (2 ^ r)) (B U : Finset (Fin r)) (u : Fin (r * 3) → F)
    (j : Fin r) :
    piece k B U u j = piece1 k u j (decide (j ∈ B)) (decide (j ∈ U)) := by
  by_cases hjB : j ∈ B <;> by_cases hjU : j ∈ U <;> by_cases hbit : bit k j <;>
    simp [piece, piece1, hjB, hjU, hbit]

lemma factor_eq_sum_piece1 (k : Fin (2 ^ r)) (u : Fin (r * 3) → F) (x : F) (j : Fin r) :
    factor k u x j = ∑ p : Bool × Bool,
      piece1 k u j p.1 p.2 * x ^ (if p.1 then 1 else 0) := by
  by_cases hbit : bit k j <;>
    simp [factor, piece1, hbit, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

lemma prod_factor_eq_sum_piece (k : Fin (2 ^ r)) (u : Fin (r * 3) → F) (x : F) :
    ∏ j, factor k u x j =
      ∑ B, ∑ U, (∏ j, piece k B U u j) * x ^ #B := by
  classical
  have hexpand : ∏ j, factor k u x j =
      ∑ choice : Fin r → Bool × Bool,
        ∏ j, piece1 k u j (choice j).1 (choice j).2 *
          x ^ (if (choice j).1 then 1 else 0) := by
    rw [Finset.prod_congr rfl (fun j _ => factor_eq_sum_piece1 k u x j)]
    exact Fintype.prod_sum _
  rw [hexpand]
  let e : (Finset (Fin r) × Finset (Fin r)) ≃ (Fin r → Bool × Bool) :=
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
    (fun choice : Fin r → Bool × Bool =>
      ∏ j, piece1 k u j (choice j).1 (choice j).2 *
        x ^ (if (choice j).1 then 1 else 0))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro U _
  have hterm : ∀ j : Fin r,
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
def Lval (x : ι → F) (f : Fin (2 ^ r) → ι → F) (k : Fin (2 ^ r)) (m : ℕ) : F :=
  ∑ i, lam x i * x i ^ m * f k i

lemma sum_lam_gval (x : ι → F) (f : Fin (2 ^ r) → ι → F) (u : Fin (r * 3) → F) :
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

variable {domain : ι ↪ F} {d : ℕ} (hcard : Fintype.card ι = d + r + 2)

include hcard in
lemma coeff_top_eq_sum_lam {P : F[X]} (hP : P.degree < d + r + 2) :
    P.coeff (d + r + 1) = ∑ i, lam domain i * P.eval (domain i) := by
  have h := Lagrange.coeff_eq_sum (s := univ) (v := domain)
    domain.injective.injOn (P := P) (by
      have hc : (univ : Finset ι).card = d + r + 2 := by simp [hcard]
      rw [hc]
      exact_mod_cast hP)
  have hc : (univ : Finset ι).card = d + r + 2 := by simp [hcard]
  rw [hc] at h
  have h' : P.coeff (d + r + 1) =
      ∑ i, P.eval (domain i) / ∏ j ∈ univ.erase i, (domain i - domain j) := by
    have h1 : d + r + 2 - 1 = d + r + 1 := by omega
    rw [h1] at h
    exact h
  rw [h']
  apply Finset.sum_congr rfl
  intro i _
  rw [lam, div_eq_mul_inv, mul_comm]

include hcard in
lemma sum_lam_eval_eq_zero_of_degree_le {P : F[X]}
    (hP : P.degree ≤ ↑(d + r)) :
    ∑ i, lam domain i * P.eval (domain i) = 0 := by
  rw [← coeff_top_eq_sum_lam hcard]
  · exact Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hP (by exact_mod_cast (by omega : d + r < d + r + 1)))
  · refine lt_of_le_of_lt hP ?_
    exact_mod_cast (by omega : d + r < d + r + 2)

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
    ∃ P : F[X], P.degree ≤ ↑(d + r) ∧ ∀ i, P.eval (domain i) = g i := by
  classical
  refine ⟨Lagrange.interpolate univ domain g, ?_, fun i =>
    Lagrange.eval_interpolate_at_node g domain.injective.injOn (mem_univ i)⟩
  have hdeg : (Lagrange.interpolate univ domain g).degree < d + r + 2 := by
    have hlt := Lagrange.degree_interpolate_lt (s := univ) g
      domain.injective.injOn
    have hc : (univ : Finset ι).card = d + r + 2 := by simp [hcard]
    rw [hc] at hlt
    exact_mod_cast hlt
  have hcoeff : (Lagrange.interpolate univ domain g).coeff (d + r + 1) = 0 := by
    rw [coeff_top_eq_sum_lam hcard hdeg]
    have heval : ∀ i, (Lagrange.interpolate univ domain g).eval (domain i) =
        g i := fun i => Lagrange.eval_interpolate_at_node g
      domain.injective.injOn (mem_univ i)
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h
    rw [heval i]
  have hdeg4 : (Lagrange.interpolate univ domain g).degree ≤ ↑(d + r + 1) := by
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hdeg (by exact_mod_cast (by
        have hm' : d + r + 1 < m := by exact_mod_cast hm
        omega : d + r + 2 ≤ m)))
  have h1 : d + r + 1 = (d + r) + 1 := by omega
  rw [h1] at hdeg4 hcoeff
  exact degree_le_of_coeff_eq_zero hdeg4 hcoeff

include hcard in
lemma witness_of_Lval_eq_zero {f : Fin (2 ^ r) → ι → F}
    (hL : ∀ k m, m ≤ r → Lval domain f k m = 0) :
    ∃ W : Fin (2 ^ r) → F[X], (∀ k, (W k).degree ≤ ↑d) ∧
      ∀ k i, (W k).eval (domain i) = f k i := by
  classical
  have key : ∀ k : Fin (2 ^ r), ∃ Q : F[X], Q.degree ≤ ↑d ∧
      ∀ i, Q.eval (domain i) = f k i := by
    intro k
    set Q := Lagrange.interpolate univ domain (f k) with hQ
    have heval : ∀ i, Q.eval (domain i) = f k i := fun i =>
      Lagrange.eval_interpolate_at_node (f k) domain.injective.injOn (mem_univ i)
    have hdeg5 : Q.degree < d + r + 2 := by
      have hlt := Lagrange.degree_interpolate_lt (s := univ) (f k)
        domain.injective.injOn
      have hc : (univ : Finset ι).card = d + r + 2 := by simp [hcard]
      rw [hc] at hlt
      exact_mod_cast hlt
    have hdeg4 : Q.degree ≤ ↑(d + r + 1) := by
      rw [Polynomial.degree_le_iff_coeff_zero]
      intro m hm
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hdeg5 (by exact_mod_cast (by
          have hm' : d + r + 1 < m := by exact_mod_cast hm
          omega : d + r + 2 ≤ m)))
    have step : ∀ m : ℕ, m ≤ r → Q.degree ≤ ↑(d + r + 1 - m) →
        Q.degree ≤ ↑(d + r - m) := by
      intro m hm hdeg
      have hcoeff : Q.coeff (d + r + 1 - m) = 0 := by
        have htop : (X ^ m * Q).coeff (d + r + 1) =
            ∑ i, lam domain i * (X ^ m * Q).eval (domain i) := by
          apply coeff_top_eq_sum_lam hcard
          refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
          have hX : (X ^ m : F[X]).degree ≤ ↑m := Polynomial.degree_X_pow_le m
          have hsum : (X ^ m : F[X]).degree + Q.degree ≤ ↑(d + r + 1) := by
            calc (X ^ m : F[X]).degree + Q.degree
                ≤ ↑m + ↑(d + r + 1 - m) := add_le_add hX hdeg
              _ = ↑(d + r + 1) := by
                  rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega : m ≤ d + r + 1)]
          refine lt_of_le_of_lt hsum ?_
          exact_mod_cast (by omega : d + r + 1 < d + r + 2)
        have hsum_eq : ∑ i, lam domain i * (X ^ m * Q).eval (domain i) =
            Lval domain f k m := by
          rw [Lval]
          apply Finset.sum_congr rfl
          intro i _
          simp only [eval_mul, eval_pow, eval_X, heval i]
          ring
        have hcoeff_eq : (X ^ m * Q).coeff (d + r + 1) = Q.coeff (d + r + 1 - m) := by
          have h1 : d + r + 1 = (d + r + 1 - m) + m := by omega
          conv_lhs => rw [h1]
          exact Polynomial.coeff_X_pow_mul Q m (d + r + 1 - m)
        rw [← hcoeff_eq, htop, hsum_eq]
        exact hL k m hm
      have h1 : d + r + 1 - m = (d + r - m) + 1 := by omega
      rw [h1] at hdeg hcoeff
      exact degree_le_of_coeff_eq_zero hdeg hcoeff
    have keydeg : ∀ m : ℕ, m ≤ r + 1 → Q.degree ≤ ↑(d + r + 1 - m) := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa using hdeg4
      | succ m ih =>
        intro hm
        have h := step m (by omega) (ih (by omega))
        have heq : d + r - m = d + r + 1 - (m + 1) := by omega
        rwa [heq] at h
    refine ⟨Q, ?_, heval⟩
    have h := keydeg (r + 1) le_rfl
    have heq : d + r + 1 - (r + 1) = d := by omega
    rwa [heq] at h
  choose W hWdeg hWeval using key
  exact ⟨W, hWdeg, hWeval⟩

include hcard in
lemma Fform_eq_zero_of_exceptional {c : Fin r → F × F × F}
    {f : Fin (2 ^ r) → ι → F}
    (h : ReedSolomon.IsFoldingExceptional domain d (d + 2) r c f) :
    Fform (Lval domain f) (uOf c) = 0 := by
  obtain ⟨P, hPdeg, S, hS, hScard, -⟩ := h
  have hSuniv : S = univ := by
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ S
    rw [hcard] at hle ⊢
    omega
  have hP3 : P.degree ≤ ↑(d + r) := hPdeg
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
lemma not_exceptional_of_Lval_eq_zero {f : Fin (2 ^ r) → ι → F}
    (hL : ∀ k m, m ≤ r → Lval domain f k m = 0)
    (c : Fin r → F × F × F) :
    ¬ ReedSolomon.IsFoldingExceptional domain d (d + 2) r c f := by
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
    · have hdeg := foldPolynomials_degree_le r d c W hWdeg
      have hc : (univ : Finset ι).card = d + r + 2 := by simp [hcard]
      rw [hc]
      refine lt_of_le_of_lt hdeg ?_
      exact_mod_cast (by omega : d + r < d + r + 2)
    · have hc : (univ : Finset ι).card = d + r + 2 := by simp [hcard]
      rw [hc]
      refine lt_of_le_of_lt hPdeg ?_
      exact_mod_cast (by omega : d + r < d + r + 2)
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


/-- Equivalence between challenges and functions on `Fin (r * 3)`. -/
def challengeEquiv (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (Fin r → F × F × F) ≃ (Fin (r * 3) → F) where
  toFun := uOf
  invFun u j := (u (idx j 0), u (idx j 1), u (idx j 2))
  left_inv c := by
    funext j
    show ((uOf c) (idx j 0), (uOf c) (idx j 1), (uOf c) (idx j 2)) = c j
    rw [uOf_idx_zero, uOf_idx_one, uOf_idx_two]
  right_inv u := by
    funext i
    have hi : i = idx (finProdFinEquiv.symm i).1
        (finProdFinEquiv.symm i).2 :=
      (Equiv.apply_symm_apply finProdFinEquiv i).symm
    rw [hi]
    by_cases h0 : (finProdFinEquiv.symm i).2 = 0
    · rw [h0]
      exact uOf_idx_zero _ _
    · by_cases h1 : (finProdFinEquiv.symm i).2 = 1
      · rw [h1]
        exact uOf_idx_one _ _
      · have h2 : (finProdFinEquiv.symm i).2 = 2 := by
          apply Fin.ext
          have hlt := (finProdFinEquiv.symm i).2.isLt
          simp only [Fin.ext_iff] at h0 h1
          omega
        rw [h2]
        exact uOf_idx_two _ _

lemma card_challenges :
    Fintype.card (Fin r → F × F × F) = Fintype.card F ^ (3 * r) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin]
  have h3 : Fintype.card F * (Fintype.card F * Fintype.card F) =
      Fintype.card F ^ 3 := by ring
  rw [h3, ← pow_mul]

section Counting

variable {domain : ι ↪ F} {d : ℕ} (hcard : Fintype.card ι = d + r + 2)

include hcard in
open Classical in
lemma card_bad_le (f : Fin (2 ^ r) → ι → F) :
    #(univ.filter fun c : Fin r → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain d (d + 2) r c f) ≤
      Fintype.card F ^ (3 * r) -
        Fintype.card F ^ r * (Fintype.card F - 1) ^ (2 * r) := by
  classical
  by_cases hL : ∃ k m, m ≤ r ∧ Lval domain f k m ≠ 0
  · have hgood_u : Fintype.card F ^ r * (Fintype.card F - 1) ^ (2 * r) ≤
        #(univ.filter fun u : Fin (r * 3) → F => Fform (Lval domain f) u ≠ 0) :=
      count_Fform_ge hL
    have hgood_c : Fintype.card F ^ r * (Fintype.card F - 1) ^ (2 * r) ≤
        #(univ.filter fun c : Fin r → F × F × F =>
          Fform (Lval domain f) (uOf c) ≠ 0) := by
      have heq := card_filter_eq_of_equiv (challengeEquiv F)
        (fun u : Fin (r * 3) → F => Fform (Lval domain f) u ≠ 0)
      rw [heq] at hgood_u
      exact hgood_u
    have hbad_le : #(univ.filter fun c : Fin r → F × F × F =>
          ReedSolomon.IsFoldingExceptional domain d (d + 2) r c f) ≤
        #(univ.filter fun c : Fin r → F × F × F =>
          ¬ Fform (Lval domain f) (uOf c) ≠ 0) := by
      apply Finset.card_le_card
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      rw [not_not]
      exact Fform_eq_zero_of_exceptional hcard hc
    have hsplit := Finset.card_filter_add_card_filter_not
      (fun c : Fin r → F × F × F => Fform (Lval domain f) (uOf c) ≠ 0)
      (s := univ)
    have htotal : (univ : Finset (Fin r → F × F × F)).card =
        Fintype.card F ^ (3 * r) := by
      rw [card_univ, card_challenges]
    rw [htotal] at hsplit
    have hgood_le_total : Fintype.card F ^ r * (Fintype.card F - 1) ^ (2 * r) ≤
        Fintype.card F ^ (3 * r) := by
      calc Fintype.card F ^ r * (Fintype.card F - 1) ^ (2 * r)
          ≤ Fintype.card F ^ r * Fintype.card F ^ (2 * r) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) (2 * r))
        _ = Fintype.card F ^ (3 * r) := by
            rw [← pow_add]
            congr 1
            omega
    omega
  · have hL0 : ∀ k m, m ≤ r → Lval domain f k m = 0 := by
      intro k m hm
      by_contra hk
      exact hL ⟨k, m, hm, hk⟩
    have hempty : (univ.filter fun c : Fin r → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain d (d + 2) r c f) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      exact not_exceptional_of_Lval_eq_zero hcard hL0 c hc
    rw [hempty]
    simp

end Counting

namespace FoldGenRAttain

-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0

/-! General-r diagonal, Muse 3 share: attainment family `x^(d+1) * J`
(J = top-row indicator) and the Fin-bit (2^r) translation.
Root: for `|ι| = d + r + 2`, `foldingMcaError domain r d (d+2)
= 1 - ((q-1)/q)^(2r)`. Muse 2 owns multilinear lemma + lower bound;
this file proves the attainment half: the family is exceptional iff
`(∏ t, θ t) * (∏ t, β t) = 0`, hence exactly `(q-1)^(2r) * q^r` good
challenges out of `q^(3r)`. Disclose #4687/#4688 as pending special
cases, not dependencies. -/

/-- Bool as a `Fin 2` digit. -/
def boolEquiv : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun j := decide (j = 1)
  left_inv b := by cases b <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- Fin-bit translation: rows `Fin (2^r)` are bit vectors `Fin r → Bool`,
bit `t` being the `2^t` digit (round `t` pairs rows differing in bit `t`). -/
def bitEquiv (r : ℕ) : (Fin r → Bool) ≃ Fin (2 ^ r) :=
  (Equiv.piCongrRight fun _ => boolEquiv).trans finFunctionFinEquiv

/-- The top row index `2^r - 1` (all bits set). -/
def topIdx (r : ℕ) : Fin (2 ^ r) :=
  ⟨2 ^ r - 1, Nat.sub_lt (by positivity) one_pos⟩

theorem sum_two_pow_fin (r : ℕ) : ∑ t : Fin r, 2 ^ (t : ℕ) = 2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega

/-- The all-ones bit vector is the top row. -/
theorem bitEquiv_all_true (r : ℕ) : bitEquiv r (fun _ => true) = topIdx r := by
  apply Fin.ext
  show (finFunctionFinEquiv (fun _ => (1 : Fin 2)) : ℕ) = 2 ^ r - 1
  rw [finFunctionFinEquiv_apply]
  simp only [Fin.val_one, one_mul]
  exact sum_two_pow_fin r


/-- Top-row indicator `J`: `1` on row `2^r - 1`, else `0`. -/
def J (r : ℕ) (k : Fin (2 ^ r)) : F := if k = topIdx r then 1 else 0

/-- Attainment family: `f k i = J k * (domain i)^(d+1)`. -/
def fam (domain : ι ↪ F) (r d : ℕ) : Fin (2 ^ r) → ι → F :=
  fun k i => J r k * (domain i) ^ (d + 1)

/-- Row polynomials of the attainment family. -/
noncomputable def rowP (r d : ℕ) : Fin (2 ^ r) → F[X] :=
  fun k => C (J r k) * X ^ (d + 1)

/-- One round's multiplier on the top row: `1 + θ * (α + β X)`. -/
noncomputable def foldFactor (x : F × F × F) : F[X] :=
  1 + C x.1 * ReedSolomon.affineMultiplier x.2.1 x.2.2

omit [DecidableEq F] in
theorem foldFactor_eq (x : F × F × F) :
    foldFactor x = C (1 + x.1 * x.2.1) + C (x.1 * x.2.2) * X := by
  simp only [foldFactor, ReedSolomon.affineMultiplier, map_add, map_mul, map_one]
  ring

omit [DecidableEq F] in
theorem J_topIdx (r : ℕ) : J r (topIdx r) = (1 : F) := by simp [J]

theorem foldRound_top (m : ℕ) (x : F × F × F) (Q : F[X]) :
    ReedSolomon.foldRoundPolynomials x (fun k => C (J (m + 1) k) * Q) =
      fun k => C (J m k) * (foldFactor x * Q) := by
  funext k
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hev : J (m + 1) (⟨2 * (k : ℕ), by
      have := k.isLt; omega⟩ : Fin (2 ^ (m + 1))) = (0 : F) := by
    unfold J
    split_ifs with h
    · have hv := congrArg Fin.val h
      simp only [topIdx] at hv
      have := k.isLt
      omega
    · rfl
  have hod : J (F := F) (m + 1) (⟨2 * (k : ℕ) + 1, by
      have := k.isLt; omega⟩ : Fin (2 ^ (m + 1))) = J m k := by
    by_cases hk : k = topIdx m
    · subst hk
      rw [J_topIdx (F := F)]
      unfold J
      split_ifs with h
      · rfl
      · exfalso
        apply h
        apply Fin.ext
        simp only [topIdx]
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
    · have hJk : J m k = (0 : F) := by simp [J, hk]
      rw [hJk]
      unfold J
      split_ifs with h1
      · exfalso
        apply hk
        have hv := congrArg Fin.val h1
        simp only [topIdx] at hv
        apply Fin.ext
        simp only [topIdx]
        have := k.isLt
        omega
      · rfl
  unfold ReedSolomon.foldRoundPolynomials Fin.evens Fin.odds
  change C (J (m + 1) (⟨2 * (k : ℕ) + 1, by have := k.isLt; omega⟩ :
        Fin (2 ^ (m + 1)))) * Q +
      ReedSolomon.affineMultiplier x.2.1 x.2.2 *
        (C (J (m + 1) (⟨2 * (k : ℕ), by have := k.isLt; omega⟩ :
            Fin (2 ^ (m + 1)))) * Q +
          C x.1 * (C (J (m + 1) (⟨2 * (k : ℕ) + 1, by have := k.isLt; omega⟩ :
            Fin (2 ^ (m + 1)))) * Q)) =
    C (J m k) * (foldFactor x * Q)
  rw [hev, hod]
  simp only [map_zero, zero_mul]
  unfold foldFactor
  ring

/-- Folding the top-row family multiplies by `∏ t, (1 + θ t * (α t + β t * X))`. -/
theorem foldPolynomials_top (r : ℕ) (c : Fin r → F × F × F) (Q : F[X]) :
    ReedSolomon.foldPolynomials r c (fun k => C (J r k) * Q) =
      (∏ t, foldFactor (c t)) * Q := by
  induction r generalizing Q with
  | zero =>
    delta ReedSolomon.foldPolynomials
    simp [ReedSolomon.foldRows_zero, J, topIdx]
  | succ r ih =>
    show ReedSolomon.foldPolynomials r (Fin.tail c)
        (ReedSolomon.foldRoundPolynomials (c 0)
          (fun k => C (J (r + 1) k) * Q)) = _
    rw [foldRound_top, ih, Fin.prod_univ_succ]
    unfold Fin.tail
    ring

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem foldWords_eval (domain : ι ↪ F) (r : ℕ) (c : Fin r → F × F × F)
    (W : Fin (2 ^ r) → F[X]) (i : ι) :
    ReedSolomon.foldWords domain r c (fun k j => (W k).eval (domain j)) i =
      (ReedSolomon.foldPolynomials r c W).eval (domain i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hround : ReedSolomon.foldRoundWords domain (c 0)
          (fun k j => (W k).eval (domain j)) =
        fun k j => (ReedSolomon.foldRoundPolynomials (c 0) W k).eval (domain j) := by
      funext k j
      unfold ReedSolomon.foldRoundWords ReedSolomon.equalDegreeWord
        ReedSolomon.foldRoundPolynomials Fin.evens Fin.odds
      simp [ReedSolomon.eval_affineMultiplier]
    unfold ReedSolomon.foldWords ReedSolomon.foldPolynomials
    simp only [ReedSolomon.foldRows_succ]
    rw [hround]
    exact ih (Fin.tail c) (ReedSolomon.foldRoundPolynomials (c 0) W)

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem fam_eq_eval_rowP (domain : ι ↪ F) (r d : ℕ) :
    fam domain r d = fun k i => (rowP r d k).eval (domain i) := by
  funext k i
  simp [fam, rowP]

/-- The folded attainment polynomial, explicitly. -/
theorem foldPolynomials_fam (r d : ℕ) (c : Fin r → F × F × F) :
    ReedSolomon.foldPolynomials r c (rowP r d) =
      (∏ t, foldFactor (c t)) * X ^ (d + 1) :=
  foldPolynomials_top r c (X ^ (d + 1))

omit [Fintype ι] [DecidableEq ι] in
theorem foldWords_fam (domain : ι ↪ F) (r d : ℕ) (c : Fin r → F × F × F) (i : ι) :
    ReedSolomon.foldWords domain r c (fam domain r d) i =
      ((∏ t, foldFactor (c t)) * X ^ (d + 1)).eval (domain i) := by
  rw [fam_eq_eval_rowP, foldWords_eval, foldPolynomials_fam]

omit [DecidableEq F] in
theorem coeff_prod_affine (r : ℕ) (u v : Fin r → F) :
    (∏ t, (C (u t) + C (v t) * X)).coeff r = ∏ t, v t ∧
      (∏ t, (C (u t) + C (v t) * X)).natDegree ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨hcoeff, hdeg⟩ := ih (fun t => u t.succ) (fun t => v t.succ)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    constructor
    · have hexp : (C (u 0) + C (v 0) * X) *
            (∏ t : Fin r, (C (u t.succ) + C (v t.succ) * X)) =
          C (u 0) * (∏ t : Fin r, (C (u t.succ) + C (v t.succ) * X)) +
            C (v 0) * (X * ∏ t : Fin r, (C (u t.succ) + C (v t.succ) * X)) := by ring
      rw [hexp]
      simp only [coeff_add, coeff_C_mul, coeff_X_mul]
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), hcoeff]
      simp
    · refine (natDegree_mul_le).trans ?_
      have h1 : (C (u 0) + C (v 0) * X).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp)
          (natDegree_mul_le.trans (by simp)))
      omega

omit [DecidableEq F] in
/-- Leading coefficient of the folded attainment polynomial. -/
theorem coeff_fold_fam (r d : ℕ) (c : Fin r → F × F × F) :
    ((∏ t, foldFactor (c t)) * X ^ (d + 1)).coeff (d + 1 + r) =
      (∏ t, (c t).1) * (∏ t, (c t).2.2) := by
  have hfac : (∏ t, foldFactor (c t)) =
      ∏ t, (C (1 + (c t).1 * (c t).2.1) + C ((c t).1 * (c t).2.2) * X) :=
    prod_congr rfl fun t _ => foldFactor_eq (c t)
  rw [hfac, mul_comm _ (X ^ (d + 1)), show d + 1 + r = r + (d + 1) from by omega,
    coeff_X_pow_mul]
  rw [(coeff_prod_affine r (fun t => 1 + (c t).1 * (c t).2.1)
    (fun t => (c t).1 * (c t).2.2)).1, Finset.prod_mul_distrib]

omit [DecidableEq F] in
theorem natDegree_fold_fam_le (r d : ℕ) (c : Fin r → F × F × F) :
    ((∏ t, foldFactor (c t)) * X ^ (d + 1)).natDegree ≤ d + 1 + r := by
  have hfac : (∏ t, foldFactor (c t)) =
      ∏ t, (C (1 + (c t).1 * (c t).2.1) + C ((c t).1 * (c t).2.2) * X) :=
    prod_congr rfl fun t _ => foldFactor_eq (c t)
  rw [hfac]
  refine (natDegree_mul_le).trans ?_
  have h := (coeff_prod_affine r (fun t => 1 + (c t).1 * (c t).2.1)
    (fun t => (c t).1 * (c t).2.2)).2
  simp only [natDegree_X_pow]
  omega

omit [DecidableEq ι] in
/-- Attainment characterization: exceptional iff `(∏ θ) * (∏ β) = 0`. -/
theorem exc_fam_iff (domain : ι ↪ F) (r d : ℕ) (hn : Fintype.card ι = d + r + 2)
    (c : Fin r → F × F × F) :
    ReedSolomon.IsFoldingExceptional domain d (d + 2) r c (fam domain r d) ↔
      (∏ t, (c t).1) * (∏ t, (c t).2.2) = 0 := by
  classical
  set G : F[X] := (∏ t, foldFactor (c t)) * X ^ (d + 1) with hG
  constructor
  · intro hexc
    by_contra hne
    obtain ⟨P, hPdeg, S, hS, hScard, -⟩ := hexc
    have hSuniv : S = univ := by
      refine eq_univ_of_card S ?_
      have hle := card_le_univ S
      rw [hn] at hle
      omega
    have hPG : P = G := by
      have hzero : P - G = 0 := by
        refine eq_zero_of_degree_lt_of_eval_finset_eq_zero (univ.map domain) ?_ ?_
        · have hGnat : G.natDegree ≤ d + r + 1 := by
            rw [hG]
            have := natDegree_fold_fam_le (F := F) r d c
            omega
          have hGdeg : G.degree ≤ ↑(d + r + 1) := degree_le_of_natDegree_le hGnat
          have hle : (P - G).degree ≤ ↑(d + r + 1) :=
            (degree_sub_le _ _).trans (max_le (hPdeg.trans (by exact_mod_cast by omega)) hGdeg)
          refine lt_of_le_of_lt hle ?_
          rw [card_map, card_univ, hn]
          exact_mod_cast (by omega : d + r + 1 < d + r + 2)
        · intro y hy
          obtain ⟨i, -, rfl⟩ := mem_map.mp hy
          rw [eval_sub, ← foldWords_fam domain r d c i,
            ← hS i (by rw [hSuniv]; exact mem_univ i), sub_self]
      exact sub_eq_zero.mp hzero
    have hcoeffP : P.coeff (d + 1 + r) = 0 :=
      coeff_eq_zero_of_degree_lt (hPdeg.trans_lt (by exact_mod_cast by omega))
    rw [hPG, hG, coeff_fold_fam] at hcoeffP
    exact hne hcoeffP
  · intro hzero
    have hGdeg : G.degree ≤ ↑(d + r) := by
      refine degree_le_of_natDegree_le ?_
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      by_cases htop : m = d + 1 + r
      · subst htop
        rw [hG, coeff_fold_fam]
        exact hzero
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
          (natDegree_fold_fam_le (F := F) r d c) (by omega))
    refine ⟨G, hGdeg, univ, fun i _ => ?_, by rw [card_univ, hn]; omega, ?_⟩
    · rw [foldWords_fam]
    · rintro ⟨W, hWdeg, -, hloss⟩
      have hKcard : d + 2 ≤ #(univ.filter fun i => ∀ k, (W k).eval (domain i) =
          fam domain r d k i) := by
        have htot := card_filter_add_card_filter_not (s := (univ : Finset ι))
          (p := fun i => ∃ k, (W k).eval (domain i) ≠ fam domain r d k i)
        rw [card_univ, hn] at htot
        have hfilter : (univ.filter fun i => ¬ ∃ k, (W k).eval (domain i) ≠
              fam domain r d k i) =
            univ.filter fun i => ∀ k, (W k).eval (domain i) = fam domain r d k i :=
          filter_congr fun i _ => by push Not; exact Iff.rfl
        rw [hfilter] at htot
        have hloss' : #(univ.filter fun i => ∃ k, (W k).eval (domain i) ≠
            fam domain r d k i) ≤ r := hloss
        omega
      set K := univ.filter fun i => ∀ k, (W k).eval (domain i) =
        fam domain r d k i with hKdef
      have hWtop : X ^ (d + 1) - W (topIdx r) = 0 := by
        refine eq_zero_of_degree_lt_of_eval_finset_eq_zero (K.map domain) ?_ ?_
        · have hle : (X ^ (d + 1) - W (topIdx r)).degree ≤ ↑(d + 1) := by
            refine (degree_sub_le _ _).trans (max_le ?_ ?_)
            · rw [degree_X_pow]
            · exact (hWdeg (topIdx r)).trans (by exact_mod_cast by omega)
          refine lt_of_le_of_lt hle ?_
          rw [card_map]
          exact_mod_cast (by omega : d + 1 < #K)
        · intro y hy
          obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
          have hiK : ∀ k, (W k).eval (domain i) = fam domain r d k i :=
            (mem_filter.mp hi).2
          rw [eval_sub, eval_pow, eval_X, hiK (topIdx r)]
          simp [fam, J_topIdx]
      have hEq : X ^ (d + 1) = W (topIdx r) := sub_eq_zero.mp hWtop
      have hdeg3 := hWdeg (topIdx r)
      rw [← hEq, degree_X_pow] at hdeg3
      have : d + 1 ≤ d := by exact_mod_cast hdeg3
      omega

variable [Fintype F]

omit [Fintype ι] [DecidableEq ι] in
theorem card_filter_prod_ne (r : ℕ) :
    #(univ.filter fun u : Fin r → F => ∏ t, u t ≠ 0) = (Fintype.card F - 1) ^ r := by
  classical
  have hset : (univ.filter fun u : Fin r → F => ∏ t, u t ≠ 0) =
      Fintype.piFinset (fun _ => univ.erase (0 : F)) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_erase,
      ne_eq, Finset.prod_ne_zero_iff]
    exact forall_congr' fun t => by tauto
  rw [hset, Fintype.card_piFinset]
  simp [card_erase_of_mem (mem_univ (0 : F))]

/-- Challenge coordinates split: `c ↦ (θ, α, β)`. -/
def chEquiv (r : ℕ) : (Fin r → F × F × F) ≃ (Fin r → F) × (Fin r → F) × (Fin r → F) where
  toFun c := (fun t => (c t).1, fun t => (c t).2.1, fun t => (c t).2.2)
  invFun p := fun t => (p.1 t, p.2.1 t, p.2.2 t)
  left_inv c := by funext t; rfl
  right_inv p := rfl

theorem card_good (r : ℕ) :
    #(univ.filter fun c : Fin r → F × F × F =>
      (∏ t, (c t).1) ≠ 0 ∧ (∏ t, (c t).2.2) ≠ 0) =
      (Fintype.card F - 1) ^ (2 * r) * Fintype.card F ^ r := by
  classical
  have step : #(univ.filter fun c : Fin r → F × F × F =>
        (∏ t, (c t).1) ≠ 0 ∧ (∏ t, (c t).2.2) ≠ 0) =
      #((univ.filter fun u : Fin r → F => ∏ t, u t ≠ 0) ×ˢ (univ : Finset (Fin r → F)) ×ˢ
        (univ.filter fun u : Fin r → F => ∏ t, u t ≠ 0)) := by
    refine card_equiv (chEquiv (F := F) r) fun c => ?_
    simp [chEquiv, mem_product]
  rw [step, card_product, card_product, card_filter_prod_ne (F := F) r, card_univ]
  simp [Fintype.card_fin]
  ring

omit [DecidableEq ι] in
attribute [local instance] Classical.propDecidable in
/-- Exact exceptional count for the attainment family. -/
theorem card_exc_fam_add (domain : ι ↪ F) (r d : ℕ)
    (hn : Fintype.card ι = d + r + 2) :
    #{c : Fin r → F × F × F |
        ReedSolomon.IsFoldingExceptional domain d (d + 2) r c (fam domain r d)} +
      (Fintype.card F - 1) ^ (2 * r) * Fintype.card F ^ r =
      Fintype.card F ^ (3 * r) := by
  classical
  have hexcfilter : (univ.filter fun c : Fin r → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain d (d + 2) r c (fam domain r d)) =
      univ.filter fun c : Fin r → F × F × F =>
        ¬ ((∏ t, (c t).1) ≠ 0 ∧ (∏ t, (c t).2.2) ≠ 0) :=
    filter_congr fun c _ => by
      rw [exc_fam_iff domain r d hn c]
      constructor
      · intro h ⟨h1, h2⟩
        exact mul_ne_zero h1 h2 h
      · intro h
        by_contra hne
        exact h ⟨fun h1 => hne (by rw [h1]; simp), fun h2 => hne (by rw [h2]; simp)⟩
  have htot := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin r → F × F × F)))
    (p := fun c => (∏ t, (c t).1) ≠ 0 ∧ (∏ t, (c t).2.2) ≠ 0)
  rw [card_univ] at htot
  have hcard : Fintype.card (Fin r → F × F × F) = Fintype.card F ^ (3 * r) := by
    simp [Fintype.card_fin, Fintype.card_prod]
    ring_nf
  rw [hcard, card_good] at htot
  rw [hexcfilter]
  omega

omit [DecidableEq ι] in
/-- Attainment half of the general-r diagonal: the error is at least
`1 - ((q-1)/q)^(2r)`. Muse 2's lower bound gives the reverse. -/
theorem attainment_le (domain : ι ↪ F) (r d : ℕ)
    (hn : Fintype.card ι = d + r + 2) :
    ENNReal.ofReal (1 - ((Fintype.card F : ℝ) - 1) ^ (2 * r) /
        (Fintype.card F : ℝ) ^ (2 * r)) ≤
      ReedSolomon.foldingMcaError domain r d (d + 2) := by
  classical
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcount := card_exc_fam_add domain r d hn
  have hcountR : (#{c : Fin r → F × F × F |
        ReedSolomon.IsFoldingExceptional domain d (d + 2) r c (fam domain r d)} : ℝ) +
      ((Fintype.card F : ℝ) - 1) ^ (2 * r) * (Fintype.card F : ℝ) ^ r =
      (Fintype.card F : ℝ) ^ (3 * r) := by
    have h : ((#{c : Fin r → F × F × F |
          ReedSolomon.IsFoldingExceptional domain d (d + 2) r c (fam domain r d)} +
        (Fintype.card F - 1) ^ (2 * r) * Fintype.card F ^ r : ℕ) : ℝ) =
        ((Fintype.card F ^ (3 * r) : ℕ) : ℝ) := by exact_mod_cast hcount
    push_cast [Nat.cast_sub hq1] at h
    convert h using 2
  refine le_trans ?_ (ReedSolomon.le_foldingMcaError domain r d (d + 2)
    (fam domain r d))
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (Fintype.card F : ℝ) ^ (3 * r) =
      (Fintype.card F : ℝ) ^ (2 * r) * (Fintype.card F : ℝ) ^ r := by
    rw [← pow_add]
    congr 1
    ring
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Fintype.card F : ℝ) ^ (3 * r))]
  have hsplit : (1 - ((Fintype.card F : ℝ) - 1) ^ (2 * r) /
        (Fintype.card F : ℝ) ^ (2 * r)) * (Fintype.card F : ℝ) ^ (3 * r) =
      (Fintype.card F : ℝ) ^ (3 * r) -
        ((Fintype.card F : ℝ) - 1) ^ (2 * r) * (Fintype.card F : ℝ) ^ r := by
    rw [h3]
    field_simp
  rw [hsplit]
  linarith

end FoldGenRAttain

/-- Exact folding error on the general diagonal `n = d + r + 2`,
`A = d + 2`, for every `r ≥ 1` and every `d`. -/
theorem result : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ι : Type) [Fintype ι] (domain : ι ↪ F) (r d : ℕ), 1 ≤ r →
    Fintype.card ι = d + r + 2 →
    ReedSolomon.foldingMcaError domain r d (d + 2) =
      ENNReal.ofReal (1 - ((Fintype.card F : ℝ) - 1) ^ (2 * r) /
        (Fintype.card F : ℝ) ^ (2 * r)) := by
  intro F _ _ _ ι _ domain r d hr hcard
  classical
  have hq : 3 ≤ Fintype.card F := by
    have h := Fintype.card_le_of_injective domain domain.injective
    rw [hcard] at h
    omega
  have hqR : (0 : ℝ) < Fintype.card F := by
    have : 0 < Fintype.card F := by omega
    exact_mod_cast this
  have hle_nat : Fintype.card F ^ r * (Fintype.card F - 1) ^ (2 * r) ≤
      Fintype.card F ^ (3 * r) := by
    calc Fintype.card F ^ r * (Fintype.card F - 1) ^ (2 * r)
        ≤ Fintype.card F ^ r * Fintype.card F ^ (2 * r) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) (2 * r))
      _ = Fintype.card F ^ (3 * r) := by
          rw [← pow_add]
          congr 1
          omega
  have hcast : ((Fintype.card F ^ (3 * r) -
        Fintype.card F ^ r * (Fintype.card F - 1) ^ (2 * r) : ℕ) : ℝ) =
      (Fintype.card F : ℝ) ^ (3 * r) -
        (Fintype.card F : ℝ) ^ r * ((Fintype.card F : ℝ) - 1) ^ (2 * r) := by
    simp only [Nat.cast_sub hle_nat, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
  have hratio : ∀ n : ℕ, n ≤ Fintype.card F ^ (3 * r) -
        Fintype.card F ^ r * (Fintype.card F - 1) ^ (2 * r) →
      (n : ℝ) / (Fintype.card F : ℝ) ^ (3 * r) ≤
        1 - ((Fintype.card F : ℝ) - 1) ^ (2 * r) /
          (Fintype.card F : ℝ) ^ (2 * r) := by
    intro n hn
    have hnR : (n : ℝ) ≤ (Fintype.card F : ℝ) ^ (3 * r) -
        (Fintype.card F : ℝ) ^ r * ((Fintype.card F : ℝ) - 1) ^ (2 * r) := by
      rw [← hcast]
      exact_mod_cast hn
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Fintype.card F : ℝ) ^ (3 * r))]
    have heq : (1 - ((Fintype.card F : ℝ) - 1) ^ (2 * r) /
        (Fintype.card F : ℝ) ^ (2 * r)) * (Fintype.card F : ℝ) ^ (3 * r) =
        (Fintype.card F : ℝ) ^ (3 * r) -
          (Fintype.card F : ℝ) ^ r * ((Fintype.card F : ℝ) - 1) ^ (2 * r) := by
      have hpow : (Fintype.card F : ℝ) ^ (3 * r) =
          (Fintype.card F : ℝ) ^ r * (Fintype.card F : ℝ) ^ (2 * r) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      field_simp
    rw [heq]
    exact hnR
  apply le_antisymm
  · unfold ReedSolomon.foldingMcaError
    apply iSup_le
    intro f
    apply ENNReal.ofReal_le_ofReal
    have hbad := card_bad_le hcard (domain := domain) f
    exact hratio _ hbad
  · exact FoldGenRAttain.attainment_le domain r d hcard

end FoldGenR
