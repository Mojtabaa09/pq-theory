import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
namespace AffineBand
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
abbrev Inst (F : Type*) := F × F × F
def ev (i : Inst F) (p : F × F) : F :=
  i.1 * p.1 + i.2.1 * p.2 + i.2.2
def mu (fam : Multiset (Inst F)) (p : F × F) : ℕ :=
  (fam.filter (fun i => ev i p = 0)).card
def sh (fam : Multiset (Inst F)) (r : ℕ) (c : F) : ℕ :=
  (Finset.univ.filter (fun y => r ≤ mu fam (c, y))).card
lemma mc (i : Inst F) (fam : Multiset (Inst F)) (p : F × F) :
    mu (i ::ₘ fam) p = mu fam p + (if ev i p = 0 then 1 else 0) := by
  unfold mu
  rw [Multiset.filter_cons]
  by_cases h : ev i p = 0 <;> simp [h]
def th (fam : Multiset (Inst F)) (r : ℕ) : ℕ :=
  ∑ c : F, sh fam r c
def wf (r s : ℕ) : Multiset (Inst F) :=
  Multiset.replicate r (1, 0, 0) + Multiset.replicate s (1, 0, -1)
lemma wc (r s : ℕ) : (wf (F := F) r s).card = r + s := by
  simp [wf]
lemma wm (r s : ℕ) (c y : F) :
    mu (wf (F := F) r s) (c, y)
      = (if c = 0 then r else 0) + (if c = 1 then s else 0) := by
  unfold mu wf
  rw [Multiset.filter_add, Multiset.card_add]
  congr 1
  · by_cases hc : c = 0
    · rw [if_pos hc]
      have : (Multiset.replicate r ((1, 0, 0) : Inst F)).filter
          (fun i => ev i (c, y) = 0)
          = Multiset.replicate r (1, 0, 0) := by
        apply Multiset.filter_eq_self.mpr
        intro i hi
        rw [Multiset.mem_replicate] at hi
        rw [hi.2]
        simp [ev, hc]
      rw [this]
      simp
    · rw [if_neg hc]
      have : (Multiset.replicate r ((1, 0, 0) : Inst F)).filter
          (fun i => ev i (c, y) = 0) = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro i hi
        rw [Multiset.mem_replicate] at hi
        rw [hi.2]
        simp [ev, hc]
      rw [this]
      simp
  · by_cases hc : c = 1
    · rw [if_pos hc]
      have : (Multiset.replicate s ((1, 0, -1) : Inst F)).filter
          (fun i => ev i (c, y) = 0)
          = Multiset.replicate s (1, 0, -1) := by
        apply Multiset.filter_eq_self.mpr
        intro i hi
        rw [Multiset.mem_replicate] at hi
        rw [hi.2]
        simp [ev, hc]
      rw [this]
      simp
    · rw [if_neg hc]
      have : (Multiset.replicate s ((1, 0, -1) : Inst F)).filter
          (fun i => ev i (c, y) = 0) = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro i hi
        rw [Multiset.mem_replicate] at hi
        rw [hi.2]
        simp only [ev]
        intro h
        apply hc
        have : c - 1 = 0 := by linear_combination h
        exact eq_of_sub_eq_zero this
      rw [this]
      simp
theorem wth {r s : ℕ} (hr : 1 ≤ r) (hs : s < r) :
    th (wf (F := F) r s) r = Fintype.card F := by
  unfold th sh
  have hslice : ∀ c : F,
      (Finset.univ.filter
        (fun y => r ≤ mu (wf (F := F) r s) (c, y))).card
        = if c = 0 then Fintype.card F else 0 := by
    intro c
    by_cases hc : c = 0
    · rw [if_pos hc]
      have : Finset.univ.filter
          (fun y => r ≤ mu (wf (F := F) r s) (c, y))
          = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [wm, if_pos hc]
        simp
      rw [this, Finset.card_univ]
    · rw [if_neg hc]
      have : Finset.univ.filter
          (fun y => r ≤ mu (wf (F := F) r s) (c, y)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        rw [wm, if_neg hc] at hy
        simp only [zero_add] at hy
        by_cases hc1 : c = 1
        · rw [if_pos hc1] at hy
          omega
        · rw [if_neg hc1] at hy
          omega
      rw [this]
      simp
  rw [Finset.sum_congr rfl (fun c _ => hslice c)]
  rw [Finset.sum_ite_eq' Finset.univ 0 (fun _ => Fintype.card F)]
  simp
lemma kca {r s a : ℕ} (hr : 3 ≤ r) (hs : s < r)
    (hexcess : (r - 1) * a ≤ r + s - 1) (ha : 2 ≤ a) :
    s = r - 1 ∧ a = 2 := by
  have h1 : 2 * (r - 1) ≤ (r - 1) * a := by
    rw [mul_comm 2 (r - 1)]
    exact Nat.mul_le_mul_left _ ha
  have ha2 : a = 2 := by
    by_contra hcon
    have ha3 : 3 ≤ a := by omega
    have h2 : 3 * (r - 1) ≤ (r - 1) * a := by
      rw [mul_comm 3 (r - 1)]
      exact Nat.mul_le_mul_left _ ha3
    omega
  exact ⟨by omega, ha2⟩
lemma ssg (fam : Multiset (Inst F)) (φ : F → F × F)
    (α β : Inst F → F)
    (heval : ∀ i x, ev i (φ x) = α i * x + β i) :
    ∑ x : F, mu fam (φ x)
      = (fam.filter (fun i => α i ≠ 0)).card
        + Fintype.card F
          * (fam.filter (fun i => α i = 0 ∧ β i = 0)).card := by
  induction fam using Multiset.induction with
  | empty => simp [mu]
  | cons i fam ih =>
    have hsum : ∑ x : F, mu (i ::ₘ fam) (φ x)
        = ∑ x : F, mu fam (φ x)
          + ∑ x : F, (if ev i (φ x) = 0 then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => mc i fam (φ x))
    rw [hsum, ih]
    by_cases hα : α i ≠ 0
    · have hone : ∑ x : F, (if ev i (φ x) = 0 then 1 else 0) = 1 := by
        have hiff : ∀ x : F, (ev i (φ x) = 0) ↔ x = -β i / α i := by
          intro x
          rw [heval i x]
          constructor
          · intro h
            field_simp [hα]
            linear_combination h
          · intro h
            rw [h]
            field_simp [hα]
            ring
        rw [Finset.sum_congr rfl (g := fun x =>
          if x = -β i / α i then 1 else 0)
          (fun x _ => by simp only [hiff x])]
        rw [Finset.sum_ite_eq' Finset.univ (-β i / α i) (fun _ => 1)]
        simp
      rw [hone]
      have hf1 : ((i ::ₘ fam).filter (fun j => α j ≠ 0)).card
          = (fam.filter (fun j => α j ≠ 0)).card + 1 := by
        rw [Multiset.filter_cons]
        simp [hα]
      have hf2 : ((i ::ₘ fam).filter
            (fun j => α j = 0 ∧ β j = 0)).card
          = (fam.filter (fun j => α j = 0 ∧ β j = 0)).card := by
        rw [Multiset.filter_cons]
        simp [hα]
      rw [hf1, hf2]
      ring
    · push_neg at hα
      by_cases hβ : β i = 0
      · have hall : ∑ x : F, (if ev i (φ x) = 0 then 1 else 0)
            = Fintype.card F := by
          rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
          · simp
          · intro x _
            rw [heval i x, hα, hβ]
            simp
        rw [hall]
        have hf1 : ((i ::ₘ fam).filter (fun j => α j ≠ 0)).card
            = (fam.filter (fun j => α j ≠ 0)).card := by
          rw [Multiset.filter_cons]
          simp [hα]
        have hf2 : ((i ::ₘ fam).filter
              (fun j => α j = 0 ∧ β j = 0)).card
            = (fam.filter (fun j => α j = 0 ∧ β j = 0)).card + 1 := by
          rw [Multiset.filter_cons]
          simp [hα, hβ]
        rw [hf1, hf2]
        ring
      · have hzero : ∑ x : F, (if ev i (φ x) = 0 then 1 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          rw [heval i x, hα]
          simp [hβ]
        rw [hzero]
        have hf1 : ((i ::ₘ fam).filter (fun j => α j ≠ 0)).card
            = (fam.filter (fun j => α j ≠ 0)).card := by
          rw [Multiset.filter_cons]
          simp [hα]
        have hf2 : ((i ::ₘ fam).filter
              (fun j => α j = 0 ∧ β j = 0)).card
            = (fam.filter (fun j => α j = 0 ∧ β j = 0)).card := by
          rw [Multiset.filter_cons]
          simp [hα, hβ]
        rw [hf1, hf2]
        simp
def shg (fam : Multiset (Inst F)) (r : ℕ) (φ : F → F × F) : ℕ :=
  (Finset.univ.filter (fun x => r ≤ mu fam (φ x))).card
lemma shml (fam : Multiset (Inst F)) (r : ℕ)
    (φ : F → F × F) :
    r * shg fam r φ ≤ ∑ x : F, mu fam (φ x) := by
  unfold shg
  calc r * (Finset.univ.filter (fun x => r ≤ mu fam (φ x))).card
      = ∑ _x ∈ Finset.univ.filter (fun x => r ≤ mu fam (φ x)), r := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x => r ≤ mu fam (φ x)),
          mu fam (φ x) :=
        Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x : F, mu fam (φ x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => Nat.zero_le _)
def cl (i : Inst F) : Option F :=
  if i.2.1 = 0 then none else some (i.1 / i.2.1)
lemma scc (fam : Multiset (Inst F)) :
    ∑ c : Option F, (fam.filter (fun i => cl i = c)).card
      = fam.card := by
  induction fam using Multiset.induction with
  | empty => simp
  | cons i fam ih =>
    have hstep : ∀ c : Option F,
        ((i ::ₘ fam).filter (fun j => cl j = c)).card
          = (fam.filter (fun j => cl j = c)).card
            + (if c = cl i then 1 else 0) := by
      intro c
      rw [Multiset.filter_cons]
      by_cases hc : cl i = c
      · simp [hc, eq_comm]
      · simp [hc, Ne.symm hc]
    rw [Finset.sum_congr rfl (fun c _ => hstep c), Finset.sum_add_distrib, ih]
    rw [Finset.sum_ite_eq' Finset.univ (cl i) (fun _ => 1)]
    simp
lemma eclo (fam : Multiset (Inst F)) {m : ℕ}
    (hcard : fam.card = m) (hm : m + 2 ≤ 2 * Fintype.card F) :
    ∃ c : Option F, (fam.filter (fun i => cl i = c)).card ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  have hsum := scc (F := F) fam
  have hge : ∑ _c : Option F, 2
      ≤ ∑ c : Option F, (fam.filter (fun i => cl i = c)).card :=
    Finset.sum_le_sum (fun c _ => hcon c)
  rw [Finset.sum_const, Finset.card_univ] at hge
  simp only [Fintype.card_option, smul_eq_mul] at hge
  omega
def hset (fam : Multiset (Inst F)) (r : ℕ) : Finset (F × F) :=
  Finset.univ.filter (fun p => r ≤ mu fam p)
lemma ssc (fam : Multiset (Inst F)) (r : ℕ)
    (φ : F → F → F × F) (coord param : F × F → F)
    (hcoord : ∀ c x, coord (φ c x) = c)
    (hparam : ∀ p, φ (coord p) (param p) = p)
    (hparam2 : ∀ c x, param (φ c x) = x) :
    ∑ c : F, shg fam r (φ c) = (hset fam r).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (s := hset fam r) (t := Finset.univ) (f := coord)
    (fun p _ => Finset.mem_univ (coord p))]
  apply Finset.sum_congr rfl
  intro c _
  unfold shg hset
  apply Finset.card_bij (fun x _ => φ c x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx, hcoord c x⟩
  · intro x₁ _ x₂ _ h
    have h1 := congrArg param h
    rw [hparam2 c x₁, hparam2 c x₂] at h1
    exact h1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨param p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : φ c (param p) = p := by
        have h := hparam p
        rw [hp.2] at h
        exact h
      rw [this]
      exact hp.1
    · have h := hparam p
      rw [hp.2] at h
      exact h
lemma seg (fam : Multiset (Inst F)) {r m : ℕ}
    (φ : F → F × F)
    (hsum : ∑ x : F, mu fam (φ x) = (m - 1) + Fintype.card F)
    (hge : ∀ x : F, 1 ≤ mu fam (φ x)) :
    (r - 1) * shg fam r φ ≤ m - 1 := by
  obtain ⟨a, ha⟩ : ∃ a, a = shg fam r φ := ⟨_, rfl⟩
  rw [← ha]
  have hsplit : ∑ x : F, mu fam (φ x)
      = ∑ x ∈ Finset.univ.filter (fun x => r ≤ mu fam (φ x)),
          mu fam (φ x)
        + ∑ x ∈ Finset.univ.filter (fun x => ¬ r ≤ mu fam (φ x)),
            mu fam (φ x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => r ≤ mu fam (φ x)) (fun x => mu fam (φ x))]
  have hhigh : r * a
      ≤ ∑ x ∈ Finset.univ.filter (fun x => r ≤ mu fam (φ x)),
          mu fam (φ x) := by
    have ha' : a = (Finset.univ.filter
        (fun x => r ≤ mu fam (φ x))).card := ha
    rw [ha']
    calc r * (Finset.univ.filter (fun x => r ≤ mu fam (φ x))).card
        = ∑ _x ∈ Finset.univ.filter (fun x => r ≤ mu fam (φ x)), r := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => r ≤ mu fam (φ x)),
            mu fam (φ x) :=
          Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
  have hlow : Fintype.card F - a
      ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬ r ≤ mu fam (φ x)),
          mu fam (φ x) := by
    calc Fintype.card F - a
        = (Finset.univ.filter (fun x => ¬ r ≤ mu fam (φ x))).card := by
          have hcard := Finset.card_filter_add_card_filter_not
            (s := Finset.univ) (fun x => r ≤ mu fam (φ x))
          rw [Finset.card_univ] at hcard
          have ha' : a = (Finset.univ.filter
              (fun x => r ≤ mu fam (φ x))).card := ha
          omega
      _ = ∑ _x ∈ Finset.univ.filter (fun x => ¬ r ≤ mu fam (φ x)), 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬ r ≤ mu fam (φ x)),
            mu fam (φ x) :=
          Finset.sum_le_sum (fun x _ => hge x)
  have haq : a ≤ Fintype.card F := by
    have ha' : a = (Finset.univ.filter
        (fun x => r ≤ mu fam (φ x))).card := ha
    rw [ha']
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      (le_of_eq Finset.card_univ)
  by_cases hr0 : r = 0
  · subst hr0
    simp
  · have hmul : (r - 1) * a + a = r * a := by
      cases r with
      | zero => simp at hr0
      | succ k => show k * a + a = (k + 1) * a; ring
    omega
lemma shlo (fam : Multiset (Inst F)) {r : ℕ} (hr : 1 ≤ r)
    (φ : F → F × F) (hsum : ∑ x : F, mu fam (φ x) < 2 * r) :
    shg fam r φ ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  have hle := shml fam r φ
  have h2 : r * 2 ≤ r * shg fam r φ :=
    Nat.mul_le_mul_left r hcon
  omega
theorem puc (fam : Multiset (Inst F)) {r s : ℕ}
    (hr : 3 ≤ r) (hs : 1 ≤ s) (hsr : s < r)
    (hcard : fam.card = r + s) (hmq : r + s + 2 ≤ 2 * Fintype.card F)
    (φ : F → F → F × F) (coord param : F × F → F)
    (hcoord : ∀ c x, coord (φ c x) = c)
    (hparam : ∀ p, φ (coord p) (param p) = p)
    (hparam2 : ∀ c x, param (φ c x) = x)
    (α γ δ : Inst F → F)
    (heval : ∀ i c x, ev i (φ c x) = α i * x + (γ i * c + δ i))
    (hP : (fam.filter (fun i => α i = 0)).card ≤ 1)
    (hγ : ∀ i ∈ fam, α i = 0 → γ i ≠ 0)
    (hcore : ∀ (i₀ : Inst F) (c₀ : F) (A₁ A₂ : F × F),
      i₀ ∈ fam → α i₀ = 0 → γ i₀ ≠ 0 →
      (∀ i ∈ fam, α i = 0 → i = i₀) →
      (fam.filter (fun i => α i = 0)).card = 1 →
      γ i₀ * c₀ + δ i₀ = 0 → s = r - 1 →
        shg fam r (φ c₀) = 2 →
      A₁ ≠ A₂ → (∃ x, A₁ = φ c₀ x) → (∃ x, A₂ = φ c₀ x) →
      r ≤ mu fam A₁ → r ≤ mu fam A₂ →
      ∑ c ∈ Finset.univ.erase c₀, shg fam r (φ c)
        ≤ Fintype.card F - 2) :
    (hset fam r).card ≤ Fintype.card F := by
  have htotal : (hset fam r).card
      = ∑ c : F, shg fam r (φ c) :=
    (ssc fam r φ coord param hcoord hparam hparam2).symm
  rw [htotal]
  have hsplitα : (fam.filter (fun i => α i ≠ 0)).card
      + (fam.filter (fun i => α i = 0)).card = r + s := by
    have h := Multiset.filter_add_not (p := fun i => α i = 0) fam
    have hcard2 := congrArg Multiset.card h
    rw [Multiset.card_add] at hcard2
    have hnot : fam.filter (fun i => ¬ α i = 0)
        = fam.filter (fun i => α i ≠ 0) := rfl
    have hnotcard := congrArg Multiset.card hnot
    omega
  have hslicesum : ∀ c : F, ∑ x : F, mu fam (φ c x)
      = (fam.filter (fun i => α i ≠ 0)).card
        + Fintype.card F
          * (fam.filter (fun i => α i = 0 ∧ γ i * c + δ i = 0)).card := by
    intro c
    exact ssg fam (φ c) α (fun i => γ i * c + δ i)
      (fun i x => heval i c x)
  by_cases hP0 : (fam.filter (fun i => α i = 0)).card = 0
  · have hle : ∀ c : F, shg fam r (φ c) ≤ 1 := by
      intro c
      apply shlo fam (by omega) (φ c)
      rw [hslicesum c]
      have hvan : (fam.filter
          (fun i => α i = 0 ∧ γ i * c + δ i = 0)).card = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc (fam.filter (fun i => α i = 0 ∧ γ i * c + δ i = 0)).card
            ≤ (fam.filter (fun i => α i = 0)).card := by
              have hff : fam.filter
                    (fun i => α i = 0 ∧ γ i * c + δ i = 0)
                  = (fam.filter (fun i => α i = 0)).filter
                      (fun i => γ i * c + δ i = 0) := by
                rw [Multiset.filter_filter]
                apply Multiset.filter_congr
                intro i _
                simp [and_comm]
              rw [hff]
              exact Multiset.card_le_card (Multiset.filter_le _ _)
          _ = 0 := hP0
      rw [hvan]
      simp only [mul_zero, add_zero]
      omega
    calc ∑ c : F, shg fam r (φ c)
        ≤ ∑ _c : F, 1 := Finset.sum_le_sum (fun c _ => hle c)
      _ = Fintype.card F := by simp
  · have hP1 : (fam.filter (fun i => α i = 0)).card = 1 := by omega
    obtain ⟨i₀, hi₀⟩ := Multiset.card_eq_one.mp hP1
    have hi₀mem : i₀ ∈ fam := by
      have : i₀ ∈ fam.filter (fun i => α i = 0) := by
        rw [hi₀]
        exact Multiset.mem_singleton_self i₀
      exact (Multiset.mem_filter.mp this).1
    have hα₀ : α i₀ = 0 := by
      have : i₀ ∈ fam.filter (fun i => α i = 0) := by
        rw [hi₀]
        exact Multiset.mem_singleton_self i₀
      exact (Multiset.mem_filter.mp this).2
    have hγ₀ : γ i₀ ≠ 0 := hγ i₀ hi₀mem hα₀
    have huniq : ∀ i ∈ fam, α i = 0 → i = i₀ := by
      intro i hi hαi
      have : i ∈ fam.filter (fun j => α j = 0) :=
        Multiset.mem_filter.mpr ⟨hi, hαi⟩
      rw [hi₀] at this
      exact Multiset.mem_singleton.mp this
    set c₀ : F := -δ i₀ / γ i₀ with hc₀
    have hβ₀ : γ i₀ * c₀ + δ i₀ = 0 := by
      rw [hc₀]
      field_simp
      ring
    have hβne : ∀ c : F, c ≠ c₀ → γ i₀ * c + δ i₀ ≠ 0 := by
      intro c hc hβ
      apply hc
      have hmul : γ i₀ * c = γ i₀ * c₀ := by
        linear_combination hβ - hβ₀
      exact mul_left_cancel₀ hγ₀ hmul
    have hvan : ∀ c : F,
        (fam.filter (fun i => α i = 0 ∧ γ i * c + δ i = 0)).card
          = if c = c₀ then 1 else 0 := by
      intro c
      have hff : fam.filter (fun i => α i = 0 ∧ γ i * c + δ i = 0)
          = (fam.filter (fun i => α i = 0)).filter
              (fun i => γ i * c + δ i = 0) := by
        rw [Multiset.filter_filter]
        apply Multiset.filter_congr
        intro i _
        simp [and_comm]
      rw [hff, hi₀]
      by_cases hc : c = c₀
      · rw [if_pos hc]
        subst hc
        rw [Multiset.filter_eq_self.mpr (fun i hi => by
          rw [Multiset.mem_singleton.mp hi]; exact hβ₀)]
        simp
      · rw [if_neg hc]
        simp [hβne c hc]
    have hother : ∀ c : F, c ≠ c₀ → shg fam r (φ c) ≤ 1 := by
      intro c hc
      apply shlo fam (by omega) (φ c)
      rw [hslicesum c, hvan c, if_neg hc]
      simp only [mul_zero, add_zero]
      omega
    have hsum0 : ∑ x : F, mu fam (φ c₀ x)
        = (r + s - 1) + Fintype.card F := by
      rw [hslicesum c₀, hvan c₀, if_pos rfl]
      simp only [mul_one]
      omega
    have hge0 : ∀ x : F, 1 ≤ mu fam (φ c₀ x) := by
      intro x
      unfold mu
      apply Multiset.card_pos_iff_exists_mem.mpr
      refine ⟨i₀, Multiset.mem_filter.mpr ⟨hi₀mem, ?_⟩⟩
      rw [heval i₀ c₀ x, hα₀, hβ₀]
      simp
    have hexcess := seg (r := r) fam (φ c₀) hsum0 hge0
    by_cases ha : shg fam r (φ c₀) ≤ 1
    · calc ∑ c : F, shg fam r (φ c)
          ≤ ∑ _c : F, 1 := by
            apply Finset.sum_le_sum
            intro c _
            by_cases hc : c = c₀
            · rw [hc]; exact ha
            · exact hother c hc
        _ = Fintype.card F := by simp
    · push_neg at ha
      obtain ⟨hs_eq, ha_eq⟩ := kca hr hsr hexcess ha
      have ha_eq' := ha_eq
      unfold shg at ha_eq
      obtain ⟨x₁, x₂, hx12, hfilter⟩ := Finset.card_eq_two.mp ha_eq
      have hx₁ : x₁ ∈ Finset.univ.filter
          (fun x => r ≤ mu fam (φ c₀ x)) := by
        rw [hfilter]
        simp
      have hx₂ : x₂ ∈ Finset.univ.filter
          (fun x => r ≤ mu fam (φ c₀ x)) := by
        rw [hfilter]
        simp [hx12]
      have hA₁ : r ≤ mu fam (φ c₀ x₁) :=
        (Finset.mem_filter.mp hx₁).2
      have hA₂ : r ≤ mu fam (φ c₀ x₂) :=
        (Finset.mem_filter.mp hx₂).2
      have hAne : φ c₀ x₁ ≠ φ c₀ x₂ := by
        intro h
        apply hx12
        have h1 := congrArg param h
        rw [hparam2 c₀ x₁, hparam2 c₀ x₂] at h1
        exact h1
      have hoff := hcore i₀ c₀ (φ c₀ x₁) (φ c₀ x₂) hi₀mem hα₀ hγ₀
        huniq hP1 hβ₀ hs_eq ha_eq' hAne ⟨x₁, rfl⟩ ⟨x₂, rfl⟩ hA₁ hA₂
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun c => shg fam r (φ c)) (Finset.mem_univ c₀)
      omega
lemma thec (fam : Multiset (Inst F)) (r : ℕ) :
    th fam r = (hset fam r).card := by
  unfold th sh
  exact ssc fam r (fun c y => (c, y))
    Prod.fst Prod.snd (fun c y => rfl) (fun p => Prod.ext rfl rfl)
    (fun c y => rfl)
lemma ma (s t : Multiset (Inst F)) (p : F × F) :
    mu (s + t) p = mu s p + mu t p := by
  simp [mu, Multiset.filter_add, Multiset.card_add]
lemma mlc (s : Multiset (Inst F)) (p : F × F) :
    mu s p ≤ s.card :=
  Multiset.card_le_card (Multiset.filter_le _ _)
lemma meis (s : Multiset (Inst F)) (p : F × F) :
    mu s p = (s.map (fun i => if ev i p = 0 then 1 else 0)).sum := by
  induction s using Multiset.induction with
  | empty => simp [mu]
  | cons i s ih =>
    rw [mc, ih]
    by_cases h : ev i p = 0 <;> simp [h, add_comm]
lemma mmms {α : Type*} (t : Multiset α) (c : ℕ)
    (g : α → ℕ) :
    (t.map (fun b => c * g b)).sum = c * (t.map g).sum := by
  induction t using Multiset.induction with
  | empty => simp
  | cons b t iht =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [mul_add, iht]
lemma msms {α : Type*} (s t : Multiset α)
    (f g : α → ℕ) :
    (s.map f).sum * (t.map g).sum
      = ((s ×ˢ t).map (fun ij => f ij.1 * g ij.2)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_mul, ih,
      Multiset.cons_product, Multiset.map_add, Multiset.sum_add]
    congr 1
    rw [Multiset.map_map]
    exact (mmms t (f a) g).symm
lemma smc {ι α : Type*} [Fintype ι] (s : Multiset α)
    (f : α → ι → ℕ) :
    (∑ z : ι, (s.map (fun i => f i z)).sum)
      = (s.map (fun i => ∑ z : ι, f i z)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [Finset.sum_add_distrib, ih]
lemma mmsl {α : Type*} (s : Multiset α) (f g : α → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) :
    (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact Nat.add_le_add (h a (Multiset.mem_cons_self a s))
      (ih (fun i hi => h i (Multiset.mem_cons_of_mem hi)))
lemma smmu (A B : Multiset (Inst F))
    (huniq : ∀ i ∈ A, ∀ j ∈ B, ∀ z z' : F × F,
      ev i z = 0 → ev j z = 0 →
      ev i z' = 0 → ev j z' = 0 → z = z') :
    (∑ z : F × F, mu A z * mu B z) ≤ A.card * B.card := by
  have hexpand : ∀ z : F × F, mu A z * mu B z
      = ((A ×ˢ B).map (fun ij =>
          if ev ij.1 z = 0 ∧ ev ij.2 z = 0 then 1 else 0)).sum := by
    intro z
    rw [meis, meis,
      msms]
    congr 1
    apply Multiset.map_congr rfl
    intro ij _
    by_cases h1 : ev ij.1 z = 0 <;>
      by_cases h2 : ev ij.2 z = 0 <;> simp [h1, h2]
  rw [Finset.sum_congr rfl (fun z _ => hexpand z),
    smc (A ×ˢ B)
      (fun ij z => if ev ij.1 z = 0 ∧ ev ij.2 z = 0
        then 1 else 0)]
  calc ((A ×ˢ B).map (fun ij => ∑ z : F × F,
        (if ev ij.1 z = 0 ∧ ev ij.2 z = 0 then 1 else 0))).sum
      ≤ ((A ×ˢ B).map (fun _ij => 1)).sum := by
        apply mmsl
        intro ij hij
        rw [Multiset.mem_product] at hij
        have hcard : (Finset.univ.filter
            (fun z => ev ij.1 z = 0 ∧ ev ij.2 z = 0)).card
            ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro z hz z' hz'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
          exact huniq ij.1 hij.1 ij.2 hij.2 z z' hz.1 hz.2 hz'.1 hz'.2
        have hsum : ∑ z : F × F,
            (if ev ij.1 z = 0 ∧ ev ij.2 z = 0 then 1 else 0)
            = (Finset.univ.filter
              (fun z => ev ij.1 z = 0
                ∧ ev ij.2 z = 0)).card := by
          rw [Finset.card_filter]
        rw [hsum]
        exact hcard
    _ = A.card * B.card := by
        simp [Multiset.card_product]
lemma foad {α : Type*} (s : Multiset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i ∈ s, ¬ (P i ∧ Q i)) :
    s.filter (fun i => P i ∨ Q i) = s.filter P + s.filter Q := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ih' := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    by_cases h1 : P a <;> by_cases h2 : Q a
    · exact absurd ⟨h1, h2⟩ (h a (Multiset.mem_cons_self a s))
    · simp [Multiset.filter_cons, h1, h2, ih', add_assoc]
    · simp [Multiset.filter_cons, h1, h2, ih', add_comm, add_left_comm]
    · simp [Multiset.filter_cons, h1, h2, ih']
theorem cb (fam : Multiset (Inst F)) {r s : ℕ}
    (hr : 3 ≤ r) (hcard : fam.card = r + s)
    (hmq : r + s + 2 ≤ 2 * Fintype.card F)
    (φ : F → F → F × F) (coord param : F × F → F)
    (hcoord : ∀ c x, coord (φ c x) = c)
    (hparam : ∀ p, φ (coord p) (param p) = p)
    (hparam2 : ∀ c x, param (φ c x) = x)
    (α γ δ : Inst F → F)
    (heval : ∀ i c x, ev i (φ c x) = α i * x + (γ i * c + δ i))
    (i₀ : Inst F) (c₀ : F) (A₁ A₂ : F × F)
    (hi₀mem : i₀ ∈ fam) (hα₀ : α i₀ = 0) (hγ₀ : γ i₀ ≠ 0)
    (huniqα : ∀ i ∈ fam, α i = 0 → i = i₀)
    (hP1 : (fam.filter (fun i => α i = 0)).card = 1)
    (hβ₀ : γ i₀ * c₀ + δ i₀ = 0) (hs_eq : s = r - 1)
    (ha2 : shg fam r (φ c₀) = 2)
    (hAne : A₁ ≠ A₂) (hA₁φ : ∃ x, A₁ = φ c₀ x) (hA₂φ : ∃ x, A₂ = φ c₀ x)
    (hA₁ : r ≤ mu fam A₁) (hA₂ : r ≤ mu fam A₂) :
    ∑ c ∈ Finset.univ.erase c₀, shg fam r (φ c)
      ≤ Fintype.card F - 2 := by
  obtain ⟨x₁, rfl⟩ := hA₁φ
  obtain ⟨x₂, rfl⟩ := hA₂φ
  have hx12 : x₁ ≠ x₂ := by
    intro h
    apply hAne
    rw [h]
  obtain ⟨fam', rfl⟩ := Multiset.exists_cons_of_mem hi₀mem
  have hcard' : fam'.card = 2 * r - 2 := by
    simp only [Multiset.card_cons] at hcard
    omega
  have hα' : ∀ i ∈ fam', α i ≠ 0 := by
    intro i hi hαi
    have hfilter : ((i₀ ::ₘ fam').filter (fun j => α j = 0)).card
        = 1 + (fam'.filter (fun j => α j = 0)).card := by
      rw [Multiset.filter_cons]
      simp [hα₀]
      omega
    rw [hP1] at hfilter
    have hpos : 0 < (fam'.filter (fun j => α j = 0)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨i, Multiset.mem_filter.mpr ⟨hi, hαi⟩⟩
    omega
  have hnotboth : ∀ i ∈ fam',
      ¬ (ev i (φ c₀ x₁) = 0 ∧ ev i (φ c₀ x₂) = 0) := by
    intro i hi hboth
    apply hα' i hi
    rw [heval i c₀ x₁] at hboth
    rw [heval i c₀ x₂] at hboth
    have hsub : α i * (x₁ - x₂) = 0 := by
      linear_combination hboth.1 - hboth.2
    rcases mul_eq_zero.mp hsub with h | h
    · exact h
    · exact absurd (eq_of_sub_eq_zero h) hx12
  set A := fam'.filter (fun i => ev i (φ c₀ x₁) = 0) with hAdef
  set B := fam'.filter (fun i => ev i (φ c₀ x₂) = 0) with hBdef
  have hAcard_ge : r - 1 ≤ A.card := by
    have h1 : mu (i₀ ::ₘ fam') (φ c₀ x₁)
        = mu fam' (φ c₀ x₁) + 1 := by
      rw [mc]
      have : ev i₀ (φ c₀ x₁) = 0 := by
        rw [heval i₀ c₀ x₁, hα₀, hβ₀]
        simp
      simp [this]
    have hAeq : A.card = mu fam' (φ c₀ x₁) := rfl
    omega
  have hBcard_ge : r - 1 ≤ B.card := by
    have h1 : mu (i₀ ::ₘ fam') (φ c₀ x₂)
        = mu fam' (φ c₀ x₂) + 1 := by
      rw [mc]
      have : ev i₀ (φ c₀ x₂) = 0 := by
        rw [heval i₀ c₀ x₂, hα₀, hβ₀]
        simp
      simp [this]
    have hBeq : B.card = mu fam' (φ c₀ x₂) := rfl
    omega
  have hAB_le : A + B ≤ fam' := by
    have hdisj : ∀ i ∈ fam',
        ¬ (ev i (φ c₀ x₁) = 0 ∧ ev i (φ c₀ x₂) = 0) :=
      hnotboth
    have hAB : A + B
        = fam'.filter (fun i => ev i (φ c₀ x₁) = 0
            ∨ ev i (φ c₀ x₂) = 0) :=
      (foad fam' _ _ hdisj).symm
    rw [hAB]
    exact Multiset.filter_le _ _
  have hABcard : A.card + B.card ≤ fam'.card := by
    have h := Multiset.card_le_card hAB_le
    rwa [Multiset.card_add] at h
  have hAcard : A.card = r - 1 := by omega
  have hBcard : B.card = r - 1 := by omega
  have hABeq : A + B = fam' :=
    Multiset.eq_of_le_of_card_le hAB_le (by
      rw [Multiset.card_add, hAcard, hBcard]
      omega)
  have hevalp : ∀ i p, ev i p
      = α i * param p + (γ i * coord p + δ i) := by
    intro i p
    conv_lhs => rw [← hparam p]
    exact heval i (coord p) (param p)
  have huniq : ∀ i ∈ A, ∀ j ∈ B, ∀ z z' : F × F,
      ev i z = 0 → ev j z = 0 →
      ev i z' = 0 → ev j z' = 0 → z = z' := by
    intro i hi j hj z z' hiz hjz hiz' hjz'
    rw [hAdef] at hi
    rw [hBdef] at hj
    have hi' := (Multiset.mem_filter.mp hi).1
    have hj' := (Multiset.mem_filter.mp hj).1
    have hiA : ev i (φ c₀ x₁) = 0 := (Multiset.mem_filter.mp hi).2
    have hjA : ev j (φ c₀ x₂) = 0 := (Multiset.mem_filter.mp hj).2
    have hαi : α i ≠ 0 := hα' i hi'
    have hαj : α j ≠ 0 := hα' j hj'
    rw [heval i c₀ x₁] at hiA
    rw [heval j c₀ x₂] at hjA
    rw [hevalp i z] at hiz
    rw [hevalp j z] at hjz
    rw [hevalp i z'] at hiz'
    rw [hevalp j z'] at hjz'
    have hdet : α i * γ j - α j * γ i ≠ 0 := by
      intro hdet
      have hcomb : α j * (α i * param z + (γ i * coord z + δ i))
          - α i * (α j * param z + (γ j * coord z + δ j))
          = α j * (α i * x₁ + (γ i * c₀ + δ i))
            - α i * (α j * x₂ + (γ j * c₀ + δ j))
            + α i * α j * (x₂ - x₁) := by
        have hd : α j * γ i = α i * γ j := by
          linear_combination -hdet
        linear_combination (coord z - c₀) * hd
      rw [hiz, hjz, hiA, hjA] at hcomb
      simp only [mul_zero, sub_zero, zero_add] at hcomb
      have : α i * α j * (x₂ - x₁) = 0 := by
        linear_combination -hcomb
      rcases mul_eq_zero.mp this with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact hαi h
        · exact hαj h
      · exact hx12 (eq_of_sub_eq_zero h).symm
    have hcoord_eq : coord z = coord z' := by
      have h1 : α i * (param z - param z')
          + γ i * (coord z - coord z') = 0 := by
        linear_combination hiz - hiz'
      have h2 : α j * (param z - param z')
          + γ j * (coord z - coord z') = 0 := by
        linear_combination hjz - hjz'
      have h3 : (α i * γ j - α j * γ i) * (coord z - coord z') = 0 := by
        linear_combination α i * h2 - α j * h1
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hdet
      · exact eq_of_sub_eq_zero h
    have hparam_eq : param z = param z' := by
      have h1 : α i * (param z - param z')
          + γ i * (coord z - coord z') = 0 := by
        linear_combination hiz - hiz'
      rw [hcoord_eq] at h1
      simp only [sub_self, mul_zero, add_zero] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hαi
      · exact eq_of_sub_eq_zero h
    have hz : z = φ (coord z) (param z) := (hparam z).symm
    have hz' : z' = φ (coord z') (param z') := (hparam z').symm
    rw [hz, hz', hcoord_eq, hparam_eq]
  have hprod : ∀ c : F, c ≠ c₀ → ∀ x : F,
      r ≤ mu (i₀ ::ₘ fam') (φ c x) →
      r - 1 ≤ mu A (φ c x) * mu B (φ c x) := by
    intro c hc x hhigh
    have hi₀ne : ev i₀ (φ c x) ≠ 0 := by
      rw [heval i₀ c x, hα₀]
      simp only [zero_mul, zero_add]
      intro hβ
      apply hc
      have : γ i₀ * (c - c₀) = 0 := by
        linear_combination hβ - hβ₀
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hγ₀
      · exact eq_of_sub_eq_zero h
    have hmult : mu (i₀ ::ₘ fam') (φ c x)
        = mu A (φ c x) + mu B (φ c x) := by
      rw [mc]
      simp only [hi₀ne, ↓reduceIte, add_zero]
      rw [← hABeq, ma]
    have hαle : mu A (φ c x) ≤ r - 1 := by
      calc mu A (φ c x) ≤ A.card := mlc A _
        _ = r - 1 := hAcard
    have hβle : mu B (φ c x) ≤ r - 1 := by
      calc mu B (φ c x) ≤ B.card := mlc B _
        _ = r - 1 := hBcard
    set a := mu A (φ c x) with ha
    set b := mu B (φ c x) with hb
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [ha', hb']
    simp only [Nat.succ_mul_succ]
    omega
  have hoff_mul : (r - 1)
        * (∑ c ∈ Finset.univ.erase c₀, shg (i₀ ::ₘ fam') r (φ c))
      ≤ (r - 1) * (r - 1) := by
    calc (r - 1)
          * (∑ c ∈ Finset.univ.erase c₀,
              shg (i₀ ::ₘ fam') r (φ c))
        = ∑ c ∈ Finset.univ.erase c₀,
            (r - 1) * shg (i₀ ::ₘ fam') r (φ c) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ c ∈ Finset.univ.erase c₀,
            ∑ x : F, mu A (φ c x) * mu B (φ c x) := by
          apply Finset.sum_le_sum
          intro c hc
          have hcne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
          unfold shg
          calc (r - 1) * (Finset.univ.filter
                (fun x => r ≤ mu (i₀ ::ₘ fam') (φ c x))).card
              = ∑ _x ∈ Finset.univ.filter
                  (fun x => r ≤ mu (i₀ ::ₘ fam') (φ c x)), (r - 1) := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ x ∈ Finset.univ.filter
                  (fun x => r ≤ mu (i₀ ::ₘ fam') (φ c x)),
                  mu A (φ c x) * mu B (φ c x) :=
                Finset.sum_le_sum (fun x hx =>
                  hprod c hcne x (Finset.mem_filter.mp hx).2)
            _ ≤ ∑ x : F, mu A (φ c x) * mu B (φ c x) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.subset_univ _)
                  (fun x _ _ => Nat.zero_le _)
      _ ≤ ∑ c : F, ∑ x : F, mu A (φ c x) * mu B (φ c x) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset c₀ Finset.univ)
            (fun c _ _ => Nat.zero_le _)
      _ = ∑ z : F × F, mu A z * mu B z := by
          let e : (F × F) ≃ (F × F) :=
            { toFun := fun cx => φ cx.1 cx.2
              invFun := fun p => (coord p, param p)
              left_inv := fun cx => Prod.ext (hcoord cx.1 cx.2)
                (hparam2 cx.1 cx.2)
              right_inv := fun p => hparam p }
          rw [← Fintype.sum_prod_type
            (fun cx : F × F => mu A (φ cx.1 cx.2)
              * mu B (φ cx.1 cx.2))]
          exact Equiv.sum_comp e (fun z => mu A z * mu B z)
      _ ≤ A.card * B.card := smmu A B huniq
      _ = (r - 1) * (r - 1) := by rw [hAcard, hBcard]
  have hoff : ∑ c ∈ Finset.univ.erase c₀,
        shg (i₀ ::ₘ fam') r (φ c) ≤ r - 1 :=
    Nat.le_of_mul_le_mul_left hoff_mul (by omega)
  have hrq : r - 1 ≤ Fintype.card F - 2 := by omega
  exact le_trans hoff hrq
theorem plane_upper (fam : Multiset (Inst F)) {r s : ℕ}
    (hr : 3 ≤ r) (hs : 1 ≤ s) (hsr : s < r)
    (hvalid : ∀ i ∈ fam, i.1 ≠ 0 ∨ i.2.1 ≠ 0)
    (hcard : fam.card = r + s) (hmq : r + s + 2 ≤ 2 * Fintype.card F)
    :
    (hset fam r).card ≤ Fintype.card F := by
  obtain ⟨c, hc⟩ := eclo fam hcard (by omega)
  match c with
  | none =>
    apply puc fam hr hs hsr hcard hmq
      (fun c y => (c, y)) Prod.fst Prod.snd
      (fun c y => rfl) (fun p => Prod.ext rfl rfl) (fun c y => rfl)
      (fun i => i.2.1) (fun i => i.1) (fun i => i.2.2)
    · intro i c x
      unfold ev
      ring
    · have hff : fam.filter (fun i => i.2.1 = 0)
          = fam.filter (fun i => cl i = none) := by
        apply Multiset.filter_congr
        intro i _
        unfold cl
        by_cases hb : i.2.1 = 0 <;> simp [hb]
      rw [hff]
      exact hc
    · intro i hi hα
      exact (hvalid i hi).resolve_right (by simp [hα])
    · intro i₀ c₀ A₁ A₂ hi₀ hα hγ huniq hP1 hβ hs_eq ha2 hAne hA₁φ hA₂φ hA₁ hA₂
      exact cb fam hr hcard hmq (fun c y => (c, y)) Prod.fst Prod.snd
        (fun c y => rfl) (fun p => Prod.ext rfl rfl) (fun c y => rfl)
        (fun i => i.2.1) (fun i => i.1) (fun i => i.2.2)
        (fun i c x => by unfold ev; ring) i₀ c₀ A₁ A₂
        hi₀ hα hγ huniq hP1 hβ hs_eq ha2 hAne hA₁φ hA₂φ hA₁ hA₂
  | some t =>
    apply puc fam hr hs hsr hcard hmq
      (fun c x => (x, c - t * x)) (fun p => p.2 + t * p.1) Prod.fst
      (fun c x => by simp)
      (fun p => Prod.ext rfl (by simp))
      (fun c x => rfl)
      (fun i => i.1 - t * i.2.1) (fun i => i.2.1) (fun i => i.2.2)
    · intro i c x
      unfold ev
      ring
    · have hff : fam.filter (fun i => i.1 - t * i.2.1 = 0)
          = fam.filter (fun i => cl i = some t) := by
        apply Multiset.filter_congr
        intro i hi
        unfold cl
        by_cases hb : i.2.1 = 0
        · have ha : i.1 ≠ 0 := (hvalid i hi).resolve_right (by simp [hb])
          simp [hb, ha]
        · simp only [hb, ↓reduceIte, Option.some.injEq]
          constructor
          · intro h
            have : i.1 = t * i.2.1 := eq_of_sub_eq_zero h
            rw [this]
            field_simp
          · intro h
            have : i.1 = t * i.2.1 := by
              rw [← h]
              field_simp
            rw [this]
            simp
      rw [hff]
      exact hc
    · intro i hi hα
      by_contra hb
      have hb0 : i.2.1 = 0 := hb
      have ha : i.1 ≠ 0 := (hvalid i hi).resolve_right (by simp [hb0])
      apply ha
      have : i.1 - t * i.2.1 = 0 := hα
      rw [hb0] at this
      simpa using this
    · intro i₀ c₀ A₁ A₂ hi₀ hα hγ huniq hP1 hβ hs_eq ha2 hAne hA₁φ hA₂φ hA₁ hA₂
      exact cb fam hr hcard hmq (fun c x => (x, c - t * x))
        (fun p => p.2 + t * p.1) Prod.fst
        (fun c x => by simp) (fun p => Prod.ext rfl (by simp))
        (fun c x => rfl)
        (fun i => i.1 - t * i.2.1) (fun i => i.2.1) (fun i => i.2.2)
        (fun i c x => by unfold ev; ring) i₀ c₀ A₁ A₂
        hi₀ hα hγ huniq hP1 hβ hs_eq ha2 hAne hA₁φ hA₂φ hA₁ hA₂
theorem root_k1 {r s : ℕ}
    (hr : 3 ≤ r) (hs : 1 ≤ s) (hsr : s < r)
    (hmq : r + s + 2 ≤ 2 * Fintype.card F) :
    (∀ fam : Multiset (Inst F),
      (∀ i ∈ fam, i.1 ≠ 0 ∨ i.2.1 ≠ 0) → fam.card = r + s →
      (hset fam r).card ≤ Fintype.card F) ∧
    ∃ fam : Multiset (Inst F),
      (∀ i ∈ fam, i.1 ≠ 0 ∨ i.2.1 ≠ 0) ∧ fam.card = r + s ∧
      (hset fam r).card = Fintype.card F := by
  refine ⟨fun fam hv hc => plane_upper fam hr hs hsr hv hc hmq,
    wf (F := F) r s, ?_, wc r s, ?_⟩
  · intro i hi
    unfold wf at hi
    rw [Multiset.mem_add] at hi
    rcases hi with hi | hi <;>
      rw [Multiset.mem_replicate] at hi <;>
      rw [hi.2] <;> simp
  · rw [← thec]
    exact wth (by omega) hsr
end AffineBand
