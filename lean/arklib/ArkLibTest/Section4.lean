import ArkLibTest.Candidate1

open Polynomial Finset

namespace FoldD1

section S4

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {x α β : Fin 4 → F} {θ : F × F}

/-- Linear independence of the pencil generators, in elementary form. -/
private def Ind (α β : Fin 4 → F) : Prop :=
  ∀ a b : F, a • α + b • β = 0 → a = 0 ∧ b = 0

/-- Error table `E_τ = α + τβ` with `τ = S - x_k`, `S = x₀+x₁+x₂+x₃`. -/
private def tab (x α β : Fin 4 → F) (k : Fin 4) : Fin 4 → F :=
  α + ((x 0 + x 1 + x 2 + x 3) - x k) • β

private def Ac (θ : F × F) (E : Fin 4 → F) : F := E 2 + θ.1 * E 3
private def Bc (θ : F × F) (E : Fin 4 → F) : F := E 1 + θ.2 * E 3

/-- Base locus `BL_θ = Z_θ(α) ∩ Z_θ(β)`. -/
private def BLs (θ : F × F) (α β : Fin 4 → F) : Finset (F × F) :=
  Zs θ.1 θ.2 α ∩ Zs θ.1 θ.2 β

/-- Pair event `{m,n}`: `y_m ∈ Z_θ(E_{τ_n})`, `y_n ∈ Z_θ(E_{τ_m})`. -/
private def Ev (x α β : Fin 4 → F) (θ : F × F) (m n : Fin 4) :
    Finset ((F × F) × (F × F)) :=
  univ.filter fun ℓ => pt ℓ (x m) ∈ Zs θ.1 θ.2 (tab x α β n) ∧
    pt ℓ (x n) ∈ Zs θ.1 θ.2 (tab x α β m)

private theorem mem_Ev {ℓ : (F × F) × (F × F)} {m n : Fin 4} :
    ℓ ∈ Ev x α β θ m n ↔ pt ℓ (x m) ∈ Zs θ.1 θ.2 (tab x α β n) ∧
      pt ℓ (x n) ∈ Zs θ.1 θ.2 (tab x α β m) := by
  simp [Ev]

private theorem Ev_symm (m n : Fin 4) : Ev x α β θ m n = Ev x α β θ n m := by
  ext ℓ; rw [mem_Ev, mem_Ev, and_comm]

private theorem Ind.ne_zero_left (h : Ind α β) : α ≠ 0 := by
  intro hα; exact one_ne_zero (h 1 0 (by simp [hα])).1
private theorem Ind.ne_zero_right (h : Ind α β) : β ≠ 0 := by
  intro hβ; exact one_ne_zero (h 0 1 (by simp [hβ])).2

/-- A nonzero linear combination of independent tables is nonzero. -/
private theorem Ind.combo_ne_zero (h : Ind α β) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    a • α + b • β ≠ 0 := by
  intro h0; rcases h a b h0 with ⟨rfl, rfl⟩; simp at hab

private theorem tab_ne_zero (h : Ind α β) (k : Fin 4) : tab x α β k ≠ 0 := by
  rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
    (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp]
  exact h.combo_ne_zero (Or.inl one_ne_zero)

private theorem tau_ne (hx : Function.Injective x) {k l : Fin 4} (hkl : k ≠ l) :
    (x 0 + x 1 + x 2 + x 3) - x k ≠ (x 0 + x 1 + x 2 + x 3) - x l := by
  intro h; exact hkl (hx (by linear_combination -h))

/-- Distinct tables are not proportional. -/
private theorem tab_not_prop (hx : Function.Injective x) (h : Ind α β)
    {k l : Fin 4} (hkl : k ≠ l) (s : F) : tab x α β l ≠ s • tab x α β k := by
  intro heq
  have h0 : (1 - s) • α + (((x 0 + x 1 + x 2 + x 3) - x l) -
      s * ((x 0 + x 1 + x 2 + x 3) - x k)) • β = 0 := by
    have hid : (1 - s) • α + (((x 0 + x 1 + x 2 + x 3) - x l) -
        s * ((x 0 + x 1 + x 2 + x 3) - x k)) • β =
        tab x α β l - s • tab x α β k := by rw [tab, tab]; module
    rw [hid, heq, sub_self]
  obtain ⟨h1, h2⟩ := h _ _ h0
  have hs : s = 1 := by linear_combination -h1
  rw [hs, one_mul] at h2
  exact tau_ne hx hkl (by linear_combination -h2)

/-- `gv` expansion: `rr·pp' + A·p + B·p' + E₃`. -/
private theorem gv_expand (θ : F × F) (E : Fin 4 → F) (p p' : F) :
    gv θ.1 θ.2 E p p' = rr θ.1 θ.2 E * p * p' + Ac θ E * p + Bc θ E * p' + E 3 := by
  unfold gv rr Ac Bc; ring

private theorem rr_combo (θ : F × F) (a b : F) :
    rr θ.1 θ.2 (a • α + b • β) = a * rr θ.1 θ.2 α + b * rr θ.1 θ.2 β := by
  unfold rr; simp; ring
private theorem Ac_combo (θ : F × F) (a b : F) :
    Ac θ (a • α + b • β) = a * Ac θ α + b * Ac θ β := by
  unfold Ac; simp; ring
private theorem Bc_combo (θ : F × F) (a b : F) :
    Bc θ (a • α + b • β) = a * Bc θ α + b * Bc θ β := by
  unfold Bc; simp; ring

private theorem rr_tab (θ : F × F) (k : Fin 4) :
    rr θ.1 θ.2 (tab x α β k) =
      rr θ.1 θ.2 α + ((x 0 + x 1 + x 2 + x 3) - x k) * rr θ.1 θ.2 β := by
  rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
    (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp, rr_combo]; ring
private theorem Ac_tab (θ : F × F) (k : Fin 4) :
    Ac θ (tab x α β k) =
      Ac θ α + ((x 0 + x 1 + x 2 + x 3) - x k) * Ac θ β := by
  rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
    (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp, Ac_combo]; ring
private theorem Bc_tab (θ : F × F) (k : Fin 4) :
    Bc θ (tab x α β k) =
      Bc θ α + ((x 0 + x 1 + x 2 + x 3) - x k) * Bc θ β := by
  rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
    (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp, Bc_combo]; ring

/-- `dt(α + τβ)` is quadratic in `τ`. -/
private theorem dt_combo (a b : F) :
    dt (a • α + b • β) = a ^ 2 * dt α +
      a * b * (α 0 * β 3 + α 3 * β 0 - α 1 * β 2 - α 2 * β 1) + b ^ 2 * dt β := by
  unfold dt; simp; ring

private theorem mem_BLs {P : F × F} :
    P ∈ BLs θ α β ↔ gv θ.1 θ.2 α P.1 P.2 = 0 ∧ gv θ.1 θ.2 β P.1 P.2 = 0 := by
  simp [BLs, mem_Zs]

/-- Base points lie in every table conic. -/
private theorem BLs_subset_tab (k : Fin 4) :
    BLs θ α β ⊆ Zs θ.1 θ.2 (tab x α β k) := by
  intro P hP
  rw [mem_BLs] at hP
  rw [mem_Zs, tab, show gv θ.1 θ.2 (α + ((x 0 + x 1 + x 2 + x 3) - x k) • β) P.1 P.2 =
      gv θ.1 θ.2 α P.1 P.2 + ((x 0 + x 1 + x 2 + x 3) - x k) * gv θ.1 θ.2 β P.1 P.2 by
    unfold gv; simp; ring, hP.1, hP.2]; ring

/-- Two distinct table conics meet exactly in the base locus. -/
private theorem tab_inter_eq_BLs (hx : Function.Injective x) {k l : Fin 4}
    (hkl : k ≠ l) :
    Zs θ.1 θ.2 (tab x α β k) ∩ Zs θ.1 θ.2 (tab x α β l) = BLs θ α β := by
  apply Subset.antisymm _ (fun P hP => mem_inter.mpr
    ⟨BLs_subset_tab k hP, BLs_subset_tab l hP⟩)
  intro P hP
  obtain ⟨hk, hl⟩ := mem_inter.mp hP
  rw [mem_Zs] at hk hl
  rw [mem_BLs]
  have hτ : ((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k) ≠ 0 :=
    sub_ne_zero.mpr (tau_ne hx (Ne.symm hkl))
  have hgv : ∀ τ : F, gv θ.1 θ.2 (α + τ • β) P.1 P.2 =
      gv θ.1 θ.2 α P.1 P.2 + τ * gv θ.1 θ.2 β P.1 P.2 := fun τ => by
    unfold gv; simp; ring
  rw [tab, hgv] at hk
  rw [tab, hgv] at hl
  constructor
  · have : (((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k)) *
        gv θ.1 θ.2 α P.1 P.2 = 0 := by
      linear_combination ((x 0 + x 1 + x 2 + x 3) - x l) * hk -
        ((x 0 + x 1 + x 2 + x 3) - x k) * hl
    exact (mul_eq_zero.mp this).resolve_left hτ
  · have : (((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k)) *
        gv θ.1 θ.2 β P.1 P.2 = 0 := by linear_combination hl - hk
    exact (mul_eq_zero.mp this).resolve_left hτ

/-- `|BL_θ| ≤ 2` when some table has `dt ≠ 0`. -/
private theorem card_BLs_le (hx : Function.Injective x) (h : Ind α β)
    {k : Fin 4} (hk : dt (tab x α β k) ≠ 0) : #(BLs θ α β) ≤ 2 := by
  obtain ⟨l, hkl⟩ : ∃ l : Fin 4, k ≠ l := by
    by_cases h0 : k = 0
    · exact ⟨1, by rw [h0]; decide⟩
    · exact ⟨0, h0⟩
  rw [← tab_inter_eq_BLs hx hkl]
  exact Zs_BL hk (fun s => tab_not_prop hx h hkl s) θ.1 θ.2

/-- Event size is the product of the two table-conic sizes. -/
private theorem card_Ev (hx : Function.Injective x) {m n : Fin 4} (hmn : m ≠ n) :
    #(Ev x α β θ m n) = #(Zs θ.1 θ.2 (tab x α β n)) * #(Zs θ.1 θ.2 (tab x α β m)) := by
  rw [Ev]
  exact card_line_prod (hx.ne hmn) _ _

attribute [local instance] Classical.propDecidable in
/-- Table-conic size lower bounds (Lemma 1.1(i), lower-bound form). -/
private theorem Zs_tab_lb (h : Ind α β) (k : Fin 4) :
    (if Emp θ.1 θ.2 (tab x α β k) then 0
     else if dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0
       then 2 * Fintype.card F - 1
     else if rr θ.1 θ.2 (tab x α β k) = 0 then Fintype.card F
     else Fintype.card F - 1) ≤ #(Zs θ.1 θ.2 (tab x α β k)) := by
  by_cases hEmp : Emp θ.1 θ.2 (tab x α β k)
  · rw [if_pos hEmp]; exact Nat.zero_le _
  · rw [if_neg hEmp]
    by_cases hcross : dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0
    · rw [if_pos hcross]; exact Zs_pair hcross.2 hcross.1
    · rw [if_neg hcross]
      by_cases hrr : rr θ.1 θ.2 (tab x α β k) = 0
      · rw [if_pos hrr]
        have hmn : (tab x α β k) 2 + θ.1 * (tab x α β k) 3 ≠ 0 ∨
            (tab x α β k) 1 + θ.2 * (tab x α β k) 3 ≠ 0 := by
          by_contra hc; push Not at hc; exact hEmp ⟨hc.1, hc.2, hrr⟩
        exact (Zs_line hrr hmn).ge
      · rw [if_neg hrr]; exact Zs_nonemp hEmp

/-- Empty table conic has size `0`. -/
private theorem Zs_emp_card (h : Ind α β) {k : Fin 4}
    (hEmp : Emp θ.1 θ.2 (tab x α β k)) : #(Zs θ.1 θ.2 (tab x α β k)) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_Zs, gv_expand] at hP
  have hEmp' := hEmp
  obtain ⟨h1, h2, h3⟩ := hEmp
  rw [show Ac θ (tab x α β k) = 0 from h1, show Bc θ (tab x α β k) = 0 from h2, h3] at hP
  simp at hP
  exact tab_ne_zero h k (emp_e3 hEmp' hP)

/-- At most one table is empty at a given `θ`. -/
private theorem emp_unique (hx : Function.Injective x) (h : Ind α β)
    {k l : Fin 4} (hkl : k ≠ l)
    (hk : Emp θ.1 θ.2 (tab x α β k)) (hl : Emp θ.1 θ.2 (tab x α β l)) : False := by
  -- An empty table is a multiple of `(θ₁θ₂, -θ₂, -θ₁, 1)`.
  have hform : ∀ (E : Fin 4 → F), Emp θ.1 θ.2 E → E ≠ 0 →
      E = (E 3) • ![θ.1 * θ.2, -θ.2, -θ.1, 1] := by
    intro E hE hE0
    have hE' := hE
    obtain ⟨h1, h2, h3⟩ := hE
    have e3 : E 3 ≠ 0 := fun he => hE0 (emp_e3 hE' he)
    have e2 : E 2 = -θ.1 * E 3 := by linear_combination h1
    have e1 : E 1 = -θ.2 * E 3 := by linear_combination h2
    have e0 : E 0 = θ.1 * θ.2 * E 3 := by
      unfold rr at h3; linear_combination h3 - θ.1 * e1 - θ.2 * e2
    funext i; fin_cases i <;> simp [e0, e1, e2] <;> ring
  have hk3 : (tab x α β k) 3 ≠ 0 :=
    fun he => tab_ne_zero h k (emp_e3 hk he)
  have hprop : tab x α β l = ((tab x α β l) 3 / (tab x α β k) 3) • tab x α β k := by
    rw [hform _ hk (tab_ne_zero h k), hform _ hl (tab_ne_zero h l), smul_smul]
    congr 1; simp; field_simp
  exact tab_not_prop hx h hkl _ hprop

/-- `R0` values of `θ`: `rr_α = rr_β = 0`. -/
private def R0 (θ : F × F) (α β : Fin 4 → F) : Prop :=
  rr θ.1 θ.2 α = 0 ∧ rr θ.1 θ.2 β = 0

/-- Number of tables with `dt = 0`. -/
private def ndt0 (x α β : Fin 4 → F) : ℕ :=
  #(univ.filter fun k : Fin 4 => dt (tab x α β k) = 0)

private theorem sum_x_of_distinct {i j m n : Fin 4} (hij : i ≠ j) (him : i ≠ m)
    (hin : i ≠ n) (hjm : j ≠ m) (hjn : j ≠ n) (hmn : m ≠ n) :
    x i + x j + x m + x n = x 0 + x 1 + x 2 + x 3 := by
  have hcard : #({i, j, m, n} : Finset (Fin 4)) = 4 := by
    rw [card_insert_of_notMem (by simp [hij, him, hin]),
      card_insert_of_notMem (by simp [hjm, hjn]), card_pair hmn]
  have huniv : ({i, j, m, n} : Finset (Fin 4)) = univ :=
    eq_univ_of_card _ (by rw [hcard]; simp)
  have hsum := congrArg (fun s : Finset (Fin 4) => ∑ k ∈ s, x k) huniv
  rw [Fin.sum_univ_four] at hsum
  rw [sum_insert (by simp [hij, him, hin]), sum_insert (by simp [hjm, hjn]),
    sum_pair hmn] at hsum
  linear_combination hsum

/-- The good union is the union of the six pair events. -/
private theorem goodUnion_eq_biUnion :
  goodUnion x α β θ = pairs4.biUnion (fun p => Ev x α β θ p.1 p.2) := by
  classical
  ext (ℓ : (F × F) × (F × F))
  constructor
  · intro hℓ
    have hℓ2 := hℓ
    simp only [goodUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ2
    obtain ⟨i, hℓ2⟩ := hℓ2
    obtain ⟨j, hℓ2⟩ := hℓ2
    obtain ⟨m, hℓ2⟩ := hℓ2
    obtain ⟨n, hℓ2⟩ := hℓ2
    have hij : i ≠ j := hℓ2.1
    have him : i ≠ m := hℓ2.2.1
    have hin : i ≠ n := hℓ2.2.2.1
    have hjm : j ≠ m := hℓ2.2.2.2.1
    have hjn : j ≠ n := hℓ2.2.2.2.2.1
    have hmn : m ≠ n := hℓ2.2.2.2.2.2.1
    have hpair : pairGood x α β θ ℓ i j m n := hℓ2.2.2.2.2.2.2
    have hsum := sum_x_of_distinct (x := x) hij him hin hjm hjn hmn
    have hEv : ℓ ∈ Ev x α β θ m n := by
      rw [mem_Ev]
      obtain ⟨h1, h2⟩ := hpair
      refine ⟨?_, ?_⟩
      · have htab : α + (x m + x i + x j) • β = tab x α β n := by
          rw [tab]; congr 1; congr 1; linear_combination hsum
        rwa [htab] at h1
      · have htab : α + (x n + x i + x j) • β = tab x α β m := by
          rw [tab]; congr 1; congr 1; linear_combination hsum
        rwa [htab] at h2
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(m, n),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hEv⟩
    · rw [Ev_symm m n] at hEv
      exact Finset.mem_biUnion.mpr ⟨(n, m),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hEv⟩
  · intro hℓ
    obtain ⟨p, hp, hEv⟩ := Finset.mem_biUnion.mp hℓ
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hmn : p.1 ≠ p.2 := ne_of_lt hlt
    obtain ⟨i, j, hij, him, hin, hjm, hjn⟩ := exists_complement_pair p.1 p.2 hmn
    have hsum := sum_x_of_distinct (x := x) hij him hin hjm hjn hmn
    rw [mem_Ev] at hEv
    unfold goodUnion
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, p.1, p.2, hij, him,
      hin, hjm, hjn, hmn, ?_, ?_⟩
    · have htab : α + (x p.1 + x i + x j) • β = tab x α β p.2 := by
        rw [tab]; congr 1; congr 1; linear_combination hsum
      rw [htab]; exact hEv.1
    · have htab : α + (x p.2 + x i + x j) • β = tab x α β p.1 := by
        rw [tab]; congr 1; congr 1; linear_combination hsum
      rw [htab]; exact hEv.2

/-- Two distinct tables with `rr = 0` force `R0`. -/
private theorem R0_of_rr_tab (hx : Function.Injective x) {k l : Fin 4} (hkl : k ≠ l)
    (hk : rr θ.1 θ.2 (tab x α β k) = 0) (hl : rr θ.1 θ.2 (tab x α β l) = 0) :
    R0 θ α β := by
  rw [rr_tab θ] at hk hl
  have hτ : ((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k) ≠ 0 :=
    sub_ne_zero.mpr (tau_ne hx (Ne.symm hkl))
  constructor
  · have h1 : (((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k)) *
        rr θ.1 θ.2 α = 0 := by
      linear_combination ((x 0 + x 1 + x 2 + x 3) - x l) * hk -
        ((x 0 + x 1 + x 2 + x 3) - x k) * hl
    exact (mul_eq_zero.mp h1).resolve_left hτ
  · have h1 : (((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k)) *
        rr θ.1 θ.2 β = 0 := by linear_combination hl - hk
    exact (mul_eq_zero.mp h1).resolve_left hτ

/-- Off `R0`, at most one table has `rr = 0`. -/
private theorem rr_tab_ne_of_ne (hx : Function.Injective x) (hR0 : ¬ R0 θ α β)
    {k l : Fin 4} (hkl : k ≠ l) (hk : rr θ.1 θ.2 (tab x α β k) = 0) :
    rr θ.1 θ.2 (tab x α β l) ≠ 0 :=
  fun hl => hR0 (R0_of_rr_tab hx hkl hk hl)

/-- Two `dt ≠ 0` tables exist when `ndt0 ≤ 2`. -/
private theorem exists_two_dt_ne (h : ndt0 x α β ≤ 2) :
    ∃ k l : Fin 4, k ≠ l ∧ dt (tab x α β k) ≠ 0 ∧ dt (tab x α β l) ≠ 0 := by
  classical
  have hcard : 2 ≤ #(univ.filter fun k : Fin 4 => ¬ dt (tab x α β k) = 0) := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) (p := fun k : Fin 4 => dt (tab x α β k) = 0)
    simp only [card_univ, Fintype.card_fin] at h1
    unfold ndt0 at h
    omega
  obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.mp (show 1 < #(univ.filter fun k : Fin 4 => ¬ dt (tab x α β k) = 0) by omega)
  exact ⟨k, l, hkl, (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hl).2⟩

/-- Off `R0`, some table has `dt ≠ 0` and `rr ≠ 0` (given two `dt ≠ 0` tables). -/
private theorem exists_dt_rr (hx : Function.Injective x) (hR0 : ¬ R0 θ α β)
    {k l : Fin 4} (hkl : k ≠ l) (hk : dt (tab x α β k) ≠ 0)
    (hl : dt (tab x α β l) ≠ 0) :
    ∃ m : Fin 4, dt (tab x α β m) ≠ 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0 := by
  by_cases hrr : rr θ.1 θ.2 (tab x α β k) = 0
  · exact ⟨l, hl, rr_tab_ne_of_ne hx hR0 hkl hrr⟩
  · exact ⟨k, hk, hrr⟩

/-- A nonzero quadratic has at most two roots. -/
private theorem card_quad_roots_le {c0 c1 c2 : F} (h : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0)) :
    #(univ.filter fun t : F => c0 + c1 * t + c2 * t ^ 2 = 0) ≤ 2 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.mp (not_le.mp hc)
  simp only [mem_filter, mem_univ, true_and] at ha hb hc'
  obtain ⟨h2, h1, h0⟩ := three_roots hab hac hbc ha hb hc'
  exact h ⟨h0, h1, h2⟩

attribute [local instance] Classical.propDecidable in
/-- At most two `R0` values of `θ` (given a `dt ≠ 0` table). -/
private theorem card_R0_le (hx : Function.Injective x) (h : Ind α β)
    {k : Fin 4} (hk : dt (tab x α β k) ≠ 0) :
    #(univ.filter fun θ : F × F => R0 θ α β) ≤ 2 := by
  obtain ⟨l, hkl⟩ : ∃ l : Fin 4, k ≠ l := by
    by_cases h0 : k = 0
    · exact ⟨1, by rw [h0]; decide⟩
    · exact ⟨0, h0⟩
  set E := tab x α β k with hE
  set E' := tab x α β l with hE'
  -- Quadratic whose roots contain all `θ₁` at `R0` values.
  set c0 : F := E 0 * E' 2 - E 2 * E' 0 with hc0
  set c1 : F := E 0 * E' 3 + E 1 * E' 2 - E 2 * E' 1 - E 3 * E' 0 with hc1
  set c2 : F := E 1 * E' 3 - E 3 * E' 1 with hc2
  have hquad : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    -- Then `E'` is proportional to `E`, contradicting independence.
    set s : F := E 3 * E' 0 - E 1 * E' 2 with hs
    simp only [hc0, hc1, hc2, hs] at h0 h1 h2
    have hentry : ∀ i : Fin 4, dt E * E' i = E i * s := by
      intro i
      fin_cases i
      · show dt E * E' 0 = E 0 * s
        unfold dt; rw [hs]; linear_combination E 1 * h0
      · show dt E * E' 1 = E 1 * s
        unfold dt; rw [hs]; linear_combination E 1 * h1 - E 0 * h2
      · show dt E * E' 2 = E 2 * s
        unfold dt; rw [hs]; linear_combination E 3 * h0
      · show dt E * E' 3 = E 3 * s
        unfold dt; rw [hs]; linear_combination E 3 * h1 - E 2 * h2
    have hprop : E' = (s / dt E) • E := by
      funext i
      have hi := hentry i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hk]
      linear_combination hi
    exact tab_not_prop hx h hkl (s / dt E) hprop
  refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans (card_quad_roots_le hquad)
  · -- `θ₁` is a root of the quadratic at `R0` values.
    rintro ⟨t1, t2⟩ hθ
    have hθ := (Finset.mem_filter.mp hθ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show c0 + c1 * t1 + c2 * t1 ^ 2 = 0
    have hrr : rr t1 t2 E = 0 := by
      rw [hE, rr_tab (t1, t2), hθ.1, hθ.2]; ring
    have hrr' : rr t1 t2 E' = 0 := by
      rw [hE', rr_tab (t1, t2), hθ.1, hθ.2]; ring
    unfold rr at hrr hrr'
    have hcross : (E 0 + t1 * E 1) * (E' 2 + t1 * E' 3) -
        (E 2 + t1 * E 3) * (E' 0 + t1 * E' 1) = 0 := by
      linear_combination (E' 2 + t1 * E' 3) * hrr - (E 2 + t1 * E 3) * hrr'
    linear_combination hcross
  · -- `θ₂` is determined by `θ₁` at `R0` values.
    rintro ⟨t1, t2⟩ hθ ⟨t1', t2'⟩ hθ' hfst
    have hθ := (Finset.mem_filter.mp hθ).2
    have hθ' := (Finset.mem_filter.mp hθ').2
    change t1 = t1' at hfst
    subst hfst
    have hrr : rr t1 t2 E = 0 := by
      rw [hE, rr_tab (t1, t2), hθ.1, hθ.2]; ring
    have hrr' : rr t1 t2' E = 0 := by
      rw [hE, rr_tab (t1, t2'), hθ'.1, hθ'.2]; ring
    unfold rr at hrr hrr'
    have hcoeff : E 2 + t1 * E 3 ≠ 0 := by
      intro hc
      apply hk
      have hconst : E 0 + t1 * E 1 = 0 := by linear_combination hrr - t2 * hc
      unfold dt
      linear_combination E 3 * hconst - E 1 * hc
    have h1 : (t2 - t2') * (E 2 + t1 * E 3) = 0 := by linear_combination hrr - hrr'
    have h2 : t2 = t2' :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hcoeff)
    rw [h2]

attribute [local instance] Classical.propDecidable in
/-- Empty-`θ` count is at most `ndt0`. -/
private theorem card_emp_le (h : Ind α β) :
    #(univ.filter fun θ : F × F => ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k)) ≤
      ndt0 x α β := by
  classical
  have hsub : (univ.filter fun θ : F × F => ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k)) ⊆
      (univ.filter fun k : Fin 4 => dt (tab x α β k) = 0).biUnion
        (fun k => univ.filter fun θ : F × F => Emp θ.1 θ.2 (tab x α β k)) := by
    intro θ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
    obtain ⟨k, hk⟩ := hθ
    refine mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, emp_dt hk⟩,
      mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  unfold ndt0
  refine (sum_le_sum fun k _ => card_emp (tab x α β k) (tab_ne_zero h k)).trans ?_
  simp

/-- Coefficients of `t ↦ gv_θ(E, ℓ(t))` as a quadratic in `t`. -/
private def gvCoeff (θ : F × F) (E : Fin 4 → F) (ℓ : (F × F) × (F × F)) :
    F × F × F :=
  (gv θ.1 θ.2 E ℓ.1.1 ℓ.2.1,
   (rr θ.1 θ.2 E * ℓ.2.1 + Ac θ E) * ℓ.1.2 +
     (rr θ.1 θ.2 E * ℓ.1.1 + Bc θ E) * ℓ.2.2,
   rr θ.1 θ.2 E * ℓ.1.2 * ℓ.2.2)

private theorem gv_pt (θ : F × F) (E : Fin 4 → F) (ℓ : (F × F) × (F × F)) (t : F) :
    gv θ.1 θ.2 E (pt ℓ t).1 (pt ℓ t).2 =
      (gvCoeff θ E ℓ).1 + (gvCoeff θ E ℓ).2.1 * t + (gvCoeff θ E ℓ).2.2 * t ^ 2 := by
  unfold gvCoeff pt
  rw [gv_expand]
  unfold Ac Bc rr gv
  ring

/-- A nonconstant line takes distinct values at distinct parameters. -/
private theorem pt_inj_of_nonconst {ℓ : (F × F) × (F × F)} {a b : F} (hab : a ≠ b)
    (hnc : ¬ (ℓ.1.2 = 0 ∧ ℓ.2.2 = 0)) : pt ℓ a ≠ pt ℓ b := by
  intro h
  apply hnc
  have h1 : ℓ.1.2 * (a - b) = 0 := by
    have := congrArg Prod.fst h
    simp only [pt] at this
    linear_combination this
  have h2 : ℓ.2.2 * (a - b) = 0 := by
    have := congrArg Prod.snd h
    simp only [pt] at this
    linear_combination this
  exact ⟨(mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hab),
    (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hab)⟩

/-- Star lemma: two adjacent events at a nonconstant line force the star
centred at the common vertex, and exclude all leaf events. -/
private theorem star_of_adjacent (hx : Function.Injective x)
    (hBL : #(BLs θ α β) ≤ 2) {ℓ : (F × F) × (F × F)} {m n p r : Fin 4}
    (hmn : m ≠ n) (hmp : m ≠ p) (hmr : m ≠ r) (hnp : n ≠ p) (hnr : n ≠ r)
    (hpr : p ≠ r) (h1 : ℓ ∈ Ev x α β θ m n) (h2 : ℓ ∈ Ev x α β θ m p)
    (hnc : ¬ (ℓ.1.2 = 0 ∧ ℓ.2.2 = 0)) :
    ℓ ∈ Ev x α β θ m r ∧ pt ℓ (x m) ∈ BLs θ α β ∧
      (∀ j : Fin 4, pt ℓ (x j) ∈ Zs θ.1 θ.2 (tab x α β m)) ∧
      (∀ a b : Fin 4, a ≠ m → b ≠ m → a ≠ b → ℓ ∉ Ev x α β θ a b) := by
  rw [mem_Ev] at h1 h2
  have hmBL : pt ℓ (x m) ∈ BLs θ α β := by
    have hmem : pt ℓ (x m) ∈ Zs θ.1 θ.2 (tab x α β n) ∩ Zs θ.1 θ.2 (tab x α β p) :=
      Finset.mem_inter.mpr ⟨h1.1, h2.1⟩
    rwa [tab_inter_eq_BLs hx hnp] at hmem
  have hall : ∀ j : Fin 4, pt ℓ (x j) ∈ Zs θ.1 θ.2 (tab x α β m) := by
    intro j
    rw [mem_Zs, gv_pt]
    have hroot : ∀ t : F, t = x m ∨ t = x n ∨ t = x p →
        (gvCoeff θ (tab x α β m) ℓ).1 + (gvCoeff θ (tab x α β m) ℓ).2.1 * t +
          (gvCoeff θ (tab x α β m) ℓ).2.2 * t ^ 2 = 0 := by
      intro t ht
      rcases ht with rfl | rfl | rfl
      · rw [← gv_pt]
        exact (mem_Zs.mp (BLs_subset_tab m hmBL))
      · rw [← gv_pt]; exact mem_Zs.mp h1.2
      · rw [← gv_pt]; exact mem_Zs.mp h2.2
    obtain ⟨hc2, hc1, hc0⟩ := three_roots (hx.ne hmn) (hx.ne hmp) (hx.ne hnp)
      (hroot _ (Or.inl rfl)) (hroot _ (Or.inr (Or.inl rfl)))
      (hroot _ (Or.inr (Or.inr rfl)))
    rw [hc0, hc1, hc2]; ring
  refine ⟨?_, hmBL, hall, ?_⟩
  · rw [mem_Ev]
    exact ⟨BLs_subset_tab r hmBL, hall r⟩
  · intro a b ham hbm hab hleaf
    rw [mem_Ev] at hleaf
    have haBL : pt ℓ (x a) ∈ BLs θ α β := by
      have hmem : pt ℓ (x a) ∈ Zs θ.1 θ.2 (tab x α β m) ∩ Zs θ.1 θ.2 (tab x α β b) :=
        Finset.mem_inter.mpr ⟨hall a, hleaf.1⟩
      rwa [tab_inter_eq_BLs hx (Ne.symm hbm)] at hmem
    have hbBL : pt ℓ (x b) ∈ BLs θ α β := by
      have hmem : pt ℓ (x b) ∈ Zs θ.1 θ.2 (tab x α β m) ∩ Zs θ.1 θ.2 (tab x α β a) :=
        Finset.mem_inter.mpr ⟨hall b, hleaf.2⟩
      rwa [tab_inter_eq_BLs hx (Ne.symm ham)] at hmem
    have hsub : ({pt ℓ (x m), pt ℓ (x a), pt ℓ (x b)} : Finset (F × F)) ⊆ BLs θ α β := by
      intro P hP
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl
      · exact hmBL
      · exact haBL
      · exact hbBL
    have d1 : pt ℓ (x m) ≠ pt ℓ (x a) :=
      pt_inj_of_nonconst (hx.ne (Ne.symm ham)) hnc
    have d2 : pt ℓ (x m) ≠ pt ℓ (x b) :=
      pt_inj_of_nonconst (hx.ne (Ne.symm hbm)) hnc
    have d3 : pt ℓ (x a) ≠ pt ℓ (x b) :=
      pt_inj_of_nonconst (hx.ne hab) hnc
    have hcard : #({pt ℓ (x m), pt ℓ (x a), pt ℓ (x b)} : Finset (F × F)) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [d1, d2]),
        Finset.card_insert_of_notMem (by simp [d3]), Finset.card_singleton]
    have := Finset.card_le_card hsub
    omega

/-- Multiplicity of a line: number of the six pair events containing it. -/
private def mult (x α β : Fin 4 → F) (θ : F × F) (ℓ : (F × F) × (F × F)) : ℕ :=
  ∑ p ∈ pairs4, if ℓ ∈ Ev x α β θ p.1 p.2 then 1 else 0

/-- Number of partition intersections containing a line. -/
private def matching (x α β : Fin 4 → F) (θ : F × F) (ℓ : (F × F) × (F × F)) : ℕ :=
  (if ℓ ∈ Ev x α β θ 0 1 ∧ ℓ ∈ Ev x α β θ 2 3 then 1 else 0) +
  (if ℓ ∈ Ev x α β θ 0 2 ∧ ℓ ∈ Ev x α β θ 1 3 then 1 else 0) +
  (if ℓ ∈ Ev x α β θ 0 3 ∧ ℓ ∈ Ev x α β θ 1 2 then 1 else 0)

private theorem mult_eq (ℓ : (F × F) × (F × F)) :
    mult x α β θ ℓ =
      (if ℓ ∈ Ev x α β θ 0 1 then 1 else 0) + (if ℓ ∈ Ev x α β θ 0 2 then 1 else 0) +
      (if ℓ ∈ Ev x α β θ 0 3 then 1 else 0) + (if ℓ ∈ Ev x α β θ 1 2 then 1 else 0) +
      (if ℓ ∈ Ev x α β θ 1 3 then 1 else 0) + (if ℓ ∈ Ev x α β θ 2 3 then 1 else 0) := by
  unfold mult
  rw [show pairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring


private theorem if_and_eq_mul {P Q : Prop} [Decidable P] [Decidable Q] :
    (if P ∧ Q then 1 else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Arithmetic form of a star constraint. -/
private theorem star_arith {P Q R S T U : Prop} [Decidable P] [Decidable Q]
    [Decidable R] [Decidable S] [Decidable T] [Decidable U]
    (h : P → Q → R ∧ ¬S ∧ ¬T ∧ ¬U) :
    (if P then 1 else 0) + (if Q then 1 else 0) ≤ 1 + (if R then 1 else 0) ∧
    (if P then 1 else 0) + (if Q then 1 else 0) + (if S then 1 else 0) ≤ 2 ∧
    (if P then 1 else 0) + (if Q then 1 else 0) + (if T then 1 else 0) ≤ 2 ∧
    (if P then 1 else 0) + (if Q then 1 else 0) + (if U then 1 else 0) ≤ 2 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> by_cases hS : S <;>
    by_cases hT : T <;> by_cases hU : U <;> simp_all <;> omega

/-- Pointwise deficit identity (Lemma 2(iv) in pointwise form). -/
private theorem mult_classify (hx : Function.Injective x)
    (hBL : #(BLs θ α β) ≤ 2) (ℓ : (F × F) × (F × F)) :
    (mult x α β θ ℓ : ℤ) - (if 1 ≤ mult x α β θ ℓ then 1 else 0) =
      matching x α β θ ℓ + 2 * (if mult x α β θ ℓ = 3 then 1 else 0) +
        2 * (if ℓ ∈ constLines (BLs θ α β) then 1 else 0) := by
  by_cases hconst : ℓ.1.2 = 0 ∧ ℓ.2.2 = 0
  · -- Constant line: every event is equivalent to the value lying in `BL`.
    have hEv : ∀ m n : Fin 4, m ≠ n →
        (ℓ ∈ Ev x α β θ m n ↔ pt ℓ (x 0) ∈ BLs θ α β) := by
      intro m n hmn
      rw [mem_Ev]
      have hpt : ∀ t : F, pt ℓ t = pt ℓ (x 0) := by
        intro t
        simp only [pt, hconst.1, hconst.2, zero_mul, add_zero]
      rw [hpt (x m), hpt (x n)]
      constructor
      · intro h
        have hmem : pt ℓ (x 0) ∈ Zs θ.1 θ.2 (tab x α β n) ∩ Zs θ.1 θ.2 (tab x α β m) :=
          Finset.mem_inter.mpr ⟨h.1, h.2⟩
        rwa [tab_inter_eq_BLs hx (Ne.symm hmn)] at hmem
      · intro h
        exact ⟨BLs_subset_tab n h, BLs_subset_tab m h⟩
    have hcl : (ℓ ∈ constLines (BLs θ α β) ↔ pt ℓ (x 0) ∈ BLs θ α β) := by
      constructor
      · intro h
        obtain ⟨P, hP, hℓ⟩ := Finset.mem_image.mp h
        have : pt ℓ (x 0) = P := by
          rw [← hℓ]
          simp only [pt, zero_mul, add_zero, Prod.mk.eta]
        rwa [this]
      · intro h
        refine Finset.mem_image.mpr ⟨pt ℓ (x 0), h, ?_⟩
        obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
        have hb1 : b1 = 0 := hconst.1
        have hb2 : b2 = 0 := hconst.2
        simp only [pt, hb1, hb2, zero_mul, add_zero]
    by_cases hpt : pt ℓ (x 0) ∈ BLs θ α β
    · have h01 := (hEv 0 1 (by decide)).mpr hpt
      have h02 := (hEv 0 2 (by decide)).mpr hpt
      have h03 := (hEv 0 3 (by decide)).mpr hpt
      have h12 := (hEv 1 2 (by decide)).mpr hpt
      have h13 := (hEv 1 3 (by decide)).mpr hpt
      have h23 := (hEv 2 3 (by decide)).mpr hpt
      rw [mult_eq, matching]
      simp [h01, h02, h03, h12, h13, h23, hcl.mpr hpt]
    · have h01 : ℓ ∉ Ev x α β θ 0 1 := fun h => hpt ((hEv 0 1 (by decide)).mp h)
      have h02 : ℓ ∉ Ev x α β θ 0 2 := fun h => hpt ((hEv 0 2 (by decide)).mp h)
      have h03 : ℓ ∉ Ev x α β θ 0 3 := fun h => hpt ((hEv 0 3 (by decide)).mp h)
      have h12 : ℓ ∉ Ev x α β θ 1 2 := fun h => hpt ((hEv 1 2 (by decide)).mp h)
      have h13 : ℓ ∉ Ev x α β θ 1 3 := fun h => hpt ((hEv 1 3 (by decide)).mp h)
      have h23 : ℓ ∉ Ev x α β θ 2 3 := fun h => hpt ((hEv 2 3 (by decide)).mp h)
      have hcl' : ℓ ∉ constLines (BLs θ α β) := fun h => hpt (hcl.mp h)
      rw [mult_eq, matching]
      simp [h01, h02, h03, h12, h13, h23, hcl']
  · -- Nonconstant: adjacent events force a star; boolean case analysis.
    have hcl : ℓ ∉ constLines (BLs θ α β) := by
      intro h
      obtain ⟨P, -, hℓ⟩ := Finset.mem_image.mp h
      apply hconst
      rw [← hℓ]
      exact ⟨rfl, rfl⟩
    -- Star constraints at each centre, for each adjacent pair.
    have star : ∀ m n p r : Fin 4, m ≠ n → m ≠ p → m ≠ r → n ≠ p → n ≠ r → p ≠ r →
        ℓ ∈ Ev x α β θ m n → ℓ ∈ Ev x α β θ m p →
        ℓ ∈ Ev x α β θ m r ∧ ℓ ∉ Ev x α β θ n p ∧ ℓ ∉ Ev x α β θ n r ∧
          ℓ ∉ Ev x α β θ p r := by
      intro m n p r hmn hmp hmr hnp hnr hpr h1 h2
      obtain ⟨h3, -, -, hleaf⟩ :=
        star_of_adjacent hx hBL hmn hmp hmr hnp hnr hpr h1 h2 hconst
      exact ⟨h3, hleaf n p (Ne.symm hmn) (Ne.symm hmp) hnp,
        hleaf n r (Ne.symm hmn) (Ne.symm hmr) hnr,
        hleaf p r (Ne.symm hmp) (Ne.symm hmr) hpr⟩
    have c0a := star 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c0b := star 0 1 3 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c0c := star 0 2 3 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c1a := star 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c1b := star 1 0 3 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c1c := star 1 2 3 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c2a := star 2 0 1 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c2b := star 2 0 3 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c2c := star 2 1 3 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c3a := star 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c3b := star 3 0 2 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c3c := star 3 1 2 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    -- Rewrite all events in the canonical orientation.
    simp only [Ev_symm 1 0, Ev_symm 2 0, Ev_symm 2 1, Ev_symm 3 0, Ev_symm 3 1,
      Ev_symm 3 2] at c0a c0b c0c c1a c1b c1c c2a c2b c2c c3a c3b c3c
    rw [mult_eq, matching, if_and_eq_mul, if_and_eq_mul, if_and_eq_mul, if_neg hcl]
    set a01 := if ℓ ∈ Ev x α β θ 0 1 then 1 else 0 with ha01
    set a02 := if ℓ ∈ Ev x α β θ 0 2 then 1 else 0 with ha02
    set a03 := if ℓ ∈ Ev x α β θ 0 3 then 1 else 0 with ha03
    set a12 := if ℓ ∈ Ev x α β θ 1 2 then 1 else 0 with ha12
    set a13 := if ℓ ∈ Ev x α β θ 1 3 then 1 else 0 with ha13
    set a23 := if ℓ ∈ Ev x α β θ 2 3 then 1 else 0 with ha23
    have k0a := star_arith c0a
    have k0b := star_arith c0b
    have k0c := star_arith c0c
    have k1a := star_arith c1a
    have k1b := star_arith c1b
    have k1c := star_arith c1c
    have k2a := star_arith c2a
    have k2b := star_arith c2b
    have k2c := star_arith c2c
    have k3a := star_arith c3a
    have k3b := star_arith c3b
    have k3c := star_arith c3c
    simp only [← ha01, ← ha02, ← ha03, ← ha12, ← ha13, ← ha23] at k0a k0b k0c k1a k1b k1c k2a k2b k2c k3a k3b k3c
    have v01 : a01 = 0 ∨ a01 = 1 := by rw [ha01]; split_ifs <;> simp
    have v02 : a02 = 0 ∨ a02 = 1 := by rw [ha02]; split_ifs <;> simp
    have v03 : a03 = 0 ∨ a03 = 1 := by rw [ha03]; split_ifs <;> simp
    have v12 : a12 = 0 ∨ a12 = 1 := by rw [ha12]; split_ifs <;> simp
    have v13 : a13 = 0 ∨ a13 = 1 := by rw [ha13]; split_ifs <;> simp
    have v23 : a23 = 0 ∨ a23 = 1 := by rw [ha23]; split_ifs <;> simp
    rcases v01 with h01 | h01 <;> rcases v02 with h02 | h02 <;>
      rcases v03 with h03 | h03 <;> rcases v12 with h12 | h12 <;>
      rcases v13 with h13 | h13 <;> rcases v23 with h23 | h23 <;>
      rw [h01, h02, h03, h12, h13, h23] at k0a k0b k0c k1a k1b k1c k2a k2b k2c k3a k3b k3c ⊢ <;> omega

/-- Sum of partition-intersection sizes. -/
private def Isum (x α β : Fin 4 → F) (θ : F × F) : ℕ :=
  #(Ev x α β θ 0 1 ∩ Ev x α β θ 2 3) + #(Ev x α β θ 0 2 ∩ Ev x α β θ 1 3) +
    #(Ev x α β θ 0 3 ∩ Ev x α β θ 1 2)

/-- Star lines (multiplicity exactly `3`). -/
private def starSet (x α β : Fin 4 → F) (θ : F × F) :
    Finset ((F × F) × (F × F)) :=
  univ.filter fun ℓ => mult x α β θ ℓ = 3

private theorem card_eq_sum_indicator {α : Type*} [Fintype α] [DecidableEq α]
    (t : Finset α) : (#t : ℤ) = ∑ ℓ : α, if ℓ ∈ t then (1 : ℤ) else 0 := by
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Deficit identity: `Σ_events - U = Σ_π I_π + 2N₃ + 2|BL|` (Lemma 1.2(i)). -/
private theorem deficit_eq (hx : Function.Injective x) (hBL : #(BLs θ α β) ≤ 2) :
    (∑ p ∈ pairs4, (#(Ev x α β θ p.1 p.2) : ℤ)) - #(goodUnion x α β θ) =
      Isum x α β θ + 2 * #(starSet x α β θ) + 2 * #(BLs θ α β) := by
  classical
  have hpoint : ∀ ℓ : (F × F) × (F × F),
      (mult x α β θ ℓ : ℤ) - (if 1 ≤ mult x α β θ ℓ then 1 else 0) =
        matching x α β θ ℓ + 2 * (if mult x α β θ ℓ = 3 then 1 else 0) +
          2 * (if ℓ ∈ constLines (BLs θ α β) then 1 else 0) :=
    fun ℓ => mult_classify hx hBL ℓ
  have hsum : (∑ ℓ : (F × F) × (F × F),
        ((mult x α β θ ℓ : ℤ) - (if 1 ≤ mult x α β θ ℓ then 1 else 0))) =
      ∑ ℓ : (F × F) × (F × F), ((matching x α β θ ℓ : ℤ) +
        2 * (if mult x α β θ ℓ = 3 then 1 else 0) +
        2 * (if ℓ ∈ constLines (BLs θ α β) then 1 else 0)) :=
    Finset.sum_congr rfl (fun ℓ _ => hpoint ℓ)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hmult : ∑ ℓ : (F × F) × (F × F), (mult x α β θ ℓ : ℤ) =
      ∑ p ∈ pairs4, (#(Ev x α β θ p.1 p.2) : ℤ) := by
    unfold mult
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (card_eq_sum_indicator _).symm
  have hgood : ∑ ℓ : (F × F) × (F × F),
      (if 1 ≤ mult x α β θ ℓ then (1 : ℤ) else 0) = #(goodUnion x α β θ) := by
    rw [card_eq_sum_indicator]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hiff : (1 ≤ mult x α β θ ℓ ↔ ℓ ∈ goodUnion x α β θ) := by
      rw [goodUnion_eq_biUnion]
      constructor
      · intro h
        unfold mult at h
        replace h : 0 < ∑ p ∈ pairs4, if ℓ ∈ Ev x α β θ p.1 p.2 then 1 else 0 := h
        rw [Finset.sum_pos_iff_of_nonneg (fun p _ => Nat.zero_le _)] at h
        obtain ⟨p, hp, hℓ⟩ := h
        refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
        by_contra hnot
        rw [if_neg hnot] at hℓ
        omega
      · intro h
        obtain ⟨p, hp, hℓ⟩ := Finset.mem_biUnion.mp h
        unfold mult
        refine (Finset.sum_pos_iff_of_nonneg (fun p _ => Nat.zero_le _)).mpr
          ⟨p, hp, ?_⟩
        simp [hℓ]
    by_cases h : 1 ≤ mult x α β θ ℓ
    · simp [h, hiff.mp h]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  have hmatch : ∑ ℓ : (F × F) × (F × F), (matching x α β θ ℓ : ℤ) =
      Isum x α β θ := by
    have key : ∀ A B : Finset ((F × F) × (F × F)),
        (∑ ℓ : (F × F) × (F × F),
          (if ℓ ∈ A ∧ ℓ ∈ B then (1 : ℤ) else 0)) = #(A ∩ B) := by
      intro A B
      rw [card_eq_sum_indicator]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases h : ℓ ∈ A ∧ ℓ ∈ B <;> simp [h, Finset.mem_inter]
    unfold matching Isum
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · exact key _ _
      · exact key _ _
    · exact key _ _
  have hstar : ∑ ℓ : (F × F) × (F × F),
      (if mult x α β θ ℓ = 3 then (1 : ℤ) else 0) = #(starSet x α β θ) := by
    rw [card_eq_sum_indicator]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases h : mult x α β θ ℓ = 3 <;> simp [h, starSet]
  have hconst : ∑ ℓ : (F × F) × (F × F),
      (if ℓ ∈ constLines (BLs θ α β) then (1 : ℤ) else 0) = #(BLs θ α β) := by
    rw [← card_constLines, card_eq_sum_indicator]
  rw [hmult, hgood, hmatch] at hsum
  have hstar' : ∑ ℓ : (F × F) × (F × F),
      (2 : ℤ) * (if mult x α β θ ℓ = 3 then 1 else 0) = 2 * #(starSet x α β θ) := by
    rw [← Finset.mul_sum, hstar]
  have hconst' : ∑ ℓ : (F × F) × (F × F),
      (2 : ℤ) * (if ℓ ∈ constLines (BLs θ α β) then 1 else 0) =
        2 * #(BLs θ α β) := by
    rw [← Finset.mul_sum, hconst]
  rw [hstar', hconst'] at hsum
  linarith

/-- Centre-`m` star lines. -/
private def centre (x α β : Fin 4 → F) (θ : F × F) (m : Fin 4) :
    Finset ((F × F) × (F × F)) :=
  univ.filter fun ℓ => pt ℓ (x m) ∈ BLs θ α β ∧
    (∀ j : Fin 4, pt ℓ (x j) ∈ Zs θ.1 θ.2 (tab x α β m)) ∧
    ¬ (ℓ.1.2 = 0 ∧ ℓ.2.2 = 0)

private theorem exists_two_ne (m : Fin 4) :
    ∃ n p : Fin 4, n ≠ m ∧ p ≠ m ∧ n ≠ p := by
  fin_cases m
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

attribute [local instance] Classical.propDecidable in
/-- Centre count bound: cross centre `≤ 2|BL|(q-1)`, line centre
`≤ |BL|(q-1)`, hyperbola/empty centre `0` (Lemma 1.2(iii), crude form). -/
private theorem card_centre_le (hx : Function.Injective x) (h : Ind α β)
    (m : Fin 4) :
    #(centre x α β θ m) ≤
      (if dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0 then 2
       else if rr θ.1 θ.2 (tab x α β m) = 0 ∧ ¬ Emp θ.1 θ.2 (tab x α β m)
         then 1 else 0) * #(BLs θ α β) * (Fintype.card F - 1) := by
  classical
  by_cases hcross : dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0
  · rw [if_pos hcross]
    -- Inject into `BL × {axis directions}`.
    set V : Finset (F × F) :=
      univ.filter fun v => v ≠ 0 ∧ (v.1 = 0 ∨ v.2 = 0) with hV
    have hVcard : #V ≤ 2 * (Fintype.card F - 1) := by
      have hsub : V ⊆ (univ.filter fun v : F × F => v ≠ 0 ∧ v.1 = 0) ∪
          (univ.filter fun v : F × F => v ≠ 0 ∧ v.2 = 0) := by
        intro v hv
        have hv := (Finset.mem_filter.mp hv).2
        rcases hv.2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hv.1, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hv.1, h2⟩)
      refine (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans ?_)
      have h1 : #(univ.filter fun v : F × F => v ≠ 0 ∧ v.1 = 0) ≤
          Fintype.card F - 1 := by
        refine (Finset.card_le_card_of_injOn (t := univ.erase (0 : F)) Prod.snd ?_ ?_).trans ?_
        · intro v hv
          have hv := (Finset.mem_filter.mp hv).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hv2
          exact hv.1 (Prod.ext hv.2 hv2)
        · intro v hv w hw hvw
          have hv := (Finset.mem_filter.mp hv).2
          have hw := (Finset.mem_filter.mp hw).2
          exact Prod.ext (hv.2.trans hw.2.symm) hvw
        · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      have h2 : #(univ.filter fun v : F × F => v ≠ 0 ∧ v.2 = 0) ≤
          Fintype.card F - 1 := by
        refine (Finset.card_le_card_of_injOn (t := univ.erase (0 : F)) Prod.fst ?_ ?_).trans ?_
        · intro v hv
          have hv := (Finset.mem_filter.mp hv).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hv1
          exact hv.1 (Prod.ext hv1 hv.2)
        · intro v hv w hw hvw
          have hv := (Finset.mem_filter.mp hv).2
          have hw := (Finset.mem_filter.mp hw).2
          exact Prod.ext hvw (hv.2.trans hw.2.symm)
        · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      omega
    refine (Finset.card_le_card_of_injOn (t := BLs θ α β ×ˢ V)
      (fun ℓ => (pt ℓ (x m), (ℓ.1.2, ℓ.2.2))) ?_ ?_).trans ?_
    · intro ℓ hℓ
      have hℓ := (Finset.mem_filter.mp hℓ).2
      refine Finset.mem_product.mpr ⟨hℓ.1, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine ⟨fun hv => hℓ.2.2 ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩, ?_⟩
      -- `rr·v₁v₂ = 0` from three roots of the quadratic.
      obtain ⟨n, p, hnm, hpm, hnp⟩ := exists_two_ne m
      have hroot : ∀ t : F, t = x m ∨ t = x n ∨ t = x p →
          (gvCoeff θ (tab x α β m) ℓ).1 + (gvCoeff θ (tab x α β m) ℓ).2.1 * t +
            (gvCoeff θ (tab x α β m) ℓ).2.2 * t ^ 2 = 0 := by
        intro t ht
        rcases ht with rfl | rfl | rfl <;> rw [← gv_pt] <;>
          exact mem_Zs.mp (hℓ.2.1 _)
      obtain ⟨hc2, -, -⟩ := three_roots (hx.ne (Ne.symm hnm)) (hx.ne (Ne.symm hpm))
        (hx.ne hnp) (hroot _ (Or.inl rfl)) (hroot _ (Or.inr (Or.inl rfl)))
        (hroot _ (Or.inr (Or.inr rfl)))
      have hv : ℓ.1.2 * ℓ.2.2 = 0 := by
        have : rr θ.1 θ.2 (tab x α β m) * (ℓ.1.2 * ℓ.2.2) = 0 := by
          unfold gvCoeff at hc2
          linear_combination hc2
        exact (mul_eq_zero.mp this).resolve_left hcross.2
      rcases mul_eq_zero.mp hv with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    · intro ℓ hℓ ℓ' hℓ' heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
      obtain ⟨⟨a1', b1'⟩, a2', b2'⟩ := ℓ'
      simp only [pt, Prod.mk.injEq] at heq
      obtain ⟨⟨h1, h2⟩, hb1, hb2⟩ := heq
      have ha1 : a1 = a1' := by linear_combination h1 - x m * hb1
      have ha2 : a2 = a2' := by linear_combination h2 - x m * hb2
      rw [ha1, ha2, hb1, hb2]
    · rw [Finset.card_product]
      calc #(BLs θ α β) * #V ≤ #(BLs θ α β) * (2 * (Fintype.card F - 1)) :=
            Nat.mul_le_mul_left _ hVcard
        _ = 2 * #(BLs θ α β) * (Fintype.card F - 1) := by ring
  · rw [if_neg hcross]
    by_cases hline : rr θ.1 θ.2 (tab x α β m) = 0 ∧
        ¬ Emp θ.1 θ.2 (tab x α β m)
    · rw [if_pos hline]
      set V : Finset (F × F) :=
        univ.filter fun v => v ≠ 0 ∧
          Ac θ (tab x α β m) * v.1 + Bc θ (tab x α β m) * v.2 = 0 with hV
      have hAB : Ac θ (tab x α β m) ≠ 0 ∨ Bc θ (tab x α β m) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hline.2 ⟨hc.1, hc.2, hline.1⟩
      have hVcard : #V ≤ Fintype.card F - 1 := by
        rcases hAB with hA | hB
        · refine (Finset.card_le_card_of_injOn (t := univ.erase (0 : F)) Prod.snd ?_ ?_).trans ?_
          · intro v hv
            have hv := (Finset.mem_filter.mp hv).2
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro hv2
            apply hv.1
            have hv1 : v.1 = 0 := by
              have : Ac θ (tab x α β m) * v.1 = 0 := by
                linear_combination hv.2 - Bc θ (tab x α β m) * hv2
              exact (mul_eq_zero.mp this).resolve_left hA
            exact Prod.ext hv1 hv2
          · intro v hv w hw hvw
            have hv := (Finset.mem_filter.mp hv).2
            have hw := (Finset.mem_filter.mp hw).2
            refine Prod.ext ?_ hvw
            have : Ac θ (tab x α β m) * (v.1 - w.1) = 0 := by
              linear_combination hv.2 - hw.2 - Bc θ (tab x α β m) * hvw
            have := (mul_eq_zero.mp this).resolve_left hA
            linear_combination this
          · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
        · refine (Finset.card_le_card_of_injOn (t := univ.erase (0 : F)) Prod.fst ?_ ?_).trans ?_
          · intro v hv
            have hv := (Finset.mem_filter.mp hv).2
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro hv1
            apply hv.1
            have hv2 : v.2 = 0 := by
              have : Bc θ (tab x α β m) * v.2 = 0 := by
                linear_combination hv.2 - Ac θ (tab x α β m) * hv1
              exact (mul_eq_zero.mp this).resolve_left hB
            exact Prod.ext hv1 hv2
          · intro v hv w hw hvw
            have hv := (Finset.mem_filter.mp hv).2
            have hw := (Finset.mem_filter.mp hw).2
            refine Prod.ext hvw ?_
            have : Bc θ (tab x α β m) * (v.2 - w.2) = 0 := by
              linear_combination hv.2 - hw.2 - Ac θ (tab x α β m) * hvw
            have := (mul_eq_zero.mp this).resolve_left hB
            linear_combination this
          · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      refine (Finset.card_le_card_of_injOn (t := BLs θ α β ×ˢ V)
        (fun ℓ => (pt ℓ (x m), (ℓ.1.2, ℓ.2.2))) ?_ ?_).trans ?_
      · intro ℓ hℓ
        have hℓ := (Finset.mem_filter.mp hℓ).2
        refine Finset.mem_product.mpr ⟨hℓ.1, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        refine ⟨fun hv => hℓ.2.2 ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩, ?_⟩
        obtain ⟨n, -, hnm, -, -⟩ := exists_two_ne m
        have hrootm : (gvCoeff θ (tab x α β m) ℓ).1 +
            (gvCoeff θ (tab x α β m) ℓ).2.1 * x m +
            (gvCoeff θ (tab x α β m) ℓ).2.2 * x m ^ 2 = 0 := by
          rw [← gv_pt]; exact mem_Zs.mp (hℓ.2.1 m)
        have hrootn : (gvCoeff θ (tab x α β m) ℓ).1 +
            (gvCoeff θ (tab x α β m) ℓ).2.1 * x n +
            (gvCoeff θ (tab x α β m) ℓ).2.2 * x n ^ 2 = 0 := by
          rw [← gv_pt]; exact mem_Zs.mp (hℓ.2.1 n)
        have hc2 : (gvCoeff θ (tab x α β m) ℓ).2.2 = 0 := by
          unfold gvCoeff
          rw [hline.1]; ring
        have hc1 : (gvCoeff θ (tab x α β m) ℓ).2.1 = 0 := by
          have h1 : (gvCoeff θ (tab x α β m) ℓ).2.1 * (x m - x n) = 0 := by
            linear_combination hrootm - hrootn - (x m ^ 2 - x n ^ 2) * hc2
          exact (mul_eq_zero.mp h1).resolve_right
            (sub_ne_zero.mpr (hx.ne (Ne.symm hnm)))
        unfold gvCoeff at hc1
        rw [hline.1] at hc1
        linear_combination hc1
      · intro ℓ hℓ ℓ' hℓ' heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
        obtain ⟨⟨a1', b1'⟩, a2', b2'⟩ := ℓ'
        simp only [pt, Prod.mk.injEq] at heq
        obtain ⟨⟨h1, h2⟩, hb1, hb2⟩ := heq
        have ha1 : a1 = a1' := by linear_combination h1 - x m * hb1
        have ha2 : a2 = a2' := by linear_combination h2 - x m * hb2
        rw [ha1, ha2, hb1, hb2]
      · rw [Finset.card_product]
        calc #(BLs θ α β) * #V ≤ #(BLs θ α β) * (Fintype.card F - 1) :=
              Nat.mul_le_mul_left _ hVcard
          _ = 1 * #(BLs θ α β) * (Fintype.card F - 1) := by ring
    · rw [if_neg hline]
      -- Hyperbola or empty centre: no centre lines.
      have hempty : centre x α β θ m = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ℓ hℓ
        have hℓ := (Finset.mem_filter.mp hℓ).2
        by_cases hEmp : Emp θ.1 θ.2 (tab x α β m)
        · have hZ : Zs θ.1 θ.2 (tab x α β m) = ∅ :=
            Finset.card_eq_zero.mp (Zs_emp_card h hEmp)
          rw [hZ] at hℓ
          exact Finset.notMem_empty _ (hℓ.2.1 0)
        · have hdt : dt (tab x α β m) ≠ 0 := by
            intro hdt
            by_cases hrr : rr θ.1 θ.2 (tab x α β m) = 0
            · exact hline ⟨hrr, hEmp⟩
            · exact hcross ⟨hdt, hrr⟩
          have hrr : rr θ.1 θ.2 (tab x α β m) ≠ 0 := by
            intro hrr
            exact hline ⟨hrr, hEmp⟩
          obtain ⟨heq, -⟩ := rigid_Zs hrr hdt (hx.ne (by decide : (0 : Fin 4) ≠ 1))
            (hx.ne (by decide : (0 : Fin 4) ≠ 2)) (hx.ne (by decide : (1 : Fin 4) ≠ 2))
            ℓ (hℓ.2.1 0) (hℓ.2.1 1) (hℓ.2.1 2)
          exact pt_inj_of_nonconst (hx.ne (by decide : (0 : Fin 4) ≠ 1)) hℓ.2.2 heq
      rw [hempty]
      simp

/-- A star line has a centre. -/
private theorem star_centre_exists (hx : Function.Injective x)
    (hBL : #(BLs θ α β) ≤ 2) {ℓ : (F × F) × (F × F)}
    (hmult : mult x α β θ ℓ = 3) :
    ∃ m : Fin 4, ℓ ∈ centre x α β θ m := by
  by_cases hconst : ℓ.1.2 = 0 ∧ ℓ.2.2 = 0
  · exfalso
    have hEv : ∀ m n : Fin 4, m ≠ n →
        (ℓ ∈ Ev x α β θ m n ↔ pt ℓ (x 0) ∈ BLs θ α β) := by
      intro m n hmn
      rw [mem_Ev]
      have hpt : ∀ t : F, pt ℓ t = pt ℓ (x 0) := by
        intro t
        simp only [pt, hconst.1, hconst.2, zero_mul, add_zero]
      rw [hpt (x m), hpt (x n)]
      constructor
      · intro h
        have hmem : pt ℓ (x 0) ∈ Zs θ.1 θ.2 (tab x α β n) ∩
            Zs θ.1 θ.2 (tab x α β m) := Finset.mem_inter.mpr ⟨h.1, h.2⟩
        rwa [tab_inter_eq_BLs hx (Ne.symm hmn)] at hmem
      · intro h
        exact ⟨BLs_subset_tab n h, BLs_subset_tab m h⟩
    rw [mult_eq] at hmult
    by_cases hpt : pt ℓ (x 0) ∈ BLs θ α β
    · simp [(hEv 0 1 (by decide)).mpr hpt, (hEv 0 2 (by decide)).mpr hpt,
        (hEv 0 3 (by decide)).mpr hpt, (hEv 1 2 (by decide)).mpr hpt,
        (hEv 1 3 (by decide)).mpr hpt, (hEv 2 3 (by decide)).mpr hpt] at hmult
    · have hn : ∀ m n : Fin 4, m ≠ n → ℓ ∉ Ev x α β θ m n :=
        fun m n hmn h => hpt ((hEv m n hmn).mp h)
      simp [hn 0 1 (by decide), hn 0 2 (by decide), hn 0 3 (by decide),
        hn 1 2 (by decide), hn 1 3 (by decide), hn 2 3 (by decide)] at hmult
  · have sc : ∀ m n p r : Fin 4, m ≠ n → m ≠ p → m ≠ r → n ≠ p → n ≠ r → p ≠ r →
        ℓ ∈ Ev x α β θ m n → ℓ ∈ Ev x α β θ m p → ℓ ∈ centre x α β θ m := by
      intro m n p r hmn hmp hmr hnp hnr hpr h1 h2
      obtain ⟨-, hmBL, hall, -⟩ :=
        star_of_adjacent hx hBL hmn hmp hmr hnp hnr hpr h1 h2 hconst
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmBL, hall, hconst⟩
    have symm : ∀ {m n : Fin 4}, ℓ ∈ Ev x α β θ m n → ℓ ∈ Ev x α β θ n m := by
      intro m n h
      rwa [Ev_symm m n] at h
    have s0a : ℓ ∈ Ev x α β θ 0 1 → ℓ ∈ Ev x α β θ 0 2 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨0, sc 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) h1 h2⟩
    have s0b : ℓ ∈ Ev x α β θ 0 1 → ℓ ∈ Ev x α β θ 0 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨0, sc 0 1 3 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) h1 h2⟩
    have s0c : ℓ ∈ Ev x α β θ 0 2 → ℓ ∈ Ev x α β θ 0 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨0, sc 0 2 3 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) h1 h2⟩
    have s1a : ℓ ∈ Ev x α β θ 0 1 → ℓ ∈ Ev x α β θ 1 2 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨1, sc 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) h2⟩
    have s1b : ℓ ∈ Ev x α β θ 0 1 → ℓ ∈ Ev x α β θ 1 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨1, sc 1 0 3 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) h2⟩
    have s1c : ℓ ∈ Ev x α β θ 1 2 → ℓ ∈ Ev x α β θ 1 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨1, sc 1 2 3 0 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) h1 h2⟩
    have s2a : ℓ ∈ Ev x α β θ 0 2 → ℓ ∈ Ev x α β θ 1 2 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨2, sc 2 0 1 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) (symm h2)⟩
    have s2b : ℓ ∈ Ev x α β θ 0 2 → ℓ ∈ Ev x α β θ 2 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨2, sc 2 0 3 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) h2⟩
    have s2c : ℓ ∈ Ev x α β θ 1 2 → ℓ ∈ Ev x α β θ 2 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨2, sc 2 1 3 0 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) h2⟩
    have s3a : ℓ ∈ Ev x α β θ 0 3 → ℓ ∈ Ev x α β θ 1 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨3, sc 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) (symm h2)⟩
    have s3b : ℓ ∈ Ev x α β θ 0 3 → ℓ ∈ Ev x α β θ 2 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨3, sc 3 0 2 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) (symm h2)⟩
    have s3c : ℓ ∈ Ev x α β θ 1 3 → ℓ ∈ Ev x α β θ 2 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨3, sc 3 1 2 0 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) (symm h2)⟩
    by_cases h01 : ℓ ∈ Ev x α β θ 0 1 <;> by_cases h02 : ℓ ∈ Ev x α β θ 0 2 <;>
      by_cases h03 : ℓ ∈ Ev x α β θ 0 3 <;> by_cases h12 : ℓ ∈ Ev x α β θ 1 2 <;>
      by_cases h13 : ℓ ∈ Ev x α β θ 1 3 <;> by_cases h23 : ℓ ∈ Ev x α β θ 2 3 <;>
      simp only [mult_eq, h01, h02, h03, h12, h13, h23, if_true, if_false] at hmult <;>
      first
        | exact s0a h01 h02
        | exact s0b h01 h03
        | exact s0c h02 h03
        | exact s1a h01 h12
        | exact s1b h01 h13
        | exact s1c h12 h13
        | exact s2a h02 h12
        | exact s2b h02 h23
        | exact s2c h12 h23
        | exact s3a h03 h13
        | exact s3b h03 h23
        | exact s3c h13 h23
        | omega

/-- Star count bounded by sum of centre counts. -/
private theorem card_starSet_le (hx : Function.Injective x)
    (hBL : #(BLs θ α β) ≤ 2) :
    #(starSet x α β θ) ≤ ∑ m : Fin 4, #(centre x α β θ m) := by
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro ℓ hℓ
  have hmult : mult x α β θ ℓ = 3 := (Finset.mem_filter.mp hℓ).2
  obtain ⟨m, hm⟩ := star_centre_exists hx hBL hmult
  exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hm⟩

private theorem gv_combo (θ : F × F) (a b : F) (p p' : F) :
    gv θ.1 θ.2 (a • α + b • β) p p' =
      a * gv θ.1 θ.2 α p p' + b * gv θ.1 θ.2 β p p' := by
  unfold gv; simp; ring

private theorem gv_tab (θ : F × F) (k : Fin 4) (p p' : F) :
    gv θ.1 θ.2 (tab x α β k) p p' =
      gv θ.1 θ.2 α p p' + ((x 0 + x 1 + x 2 + x 3) - x k) *
        gv θ.1 θ.2 β p p' := by
  rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
    (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp, gv_combo]
  ring

/-- Partition parameter `δ_π` (non-collision case). -/
private def pDeltaPar (x : Fin 4 → F) (m n r s : Fin 4) : F :=
  (x r * x s - x m * x n) / ((x m + x n) - (x r + x s))

/-- Partition coefficients: `a = L·(pCA - pDA·t)`, `b = L·(pCB + pDB·t)`. -/
private def pDA (x : Fin 4 → F) (m n r s : Fin 4) : F :=
  if x m + x n = x r + x s then 1
  else (x 0 + x 1 + x 2 + x 3) + pDeltaPar x m n r s
private def pDB (x : Fin 4 → F) (m n r s : Fin 4) : F :=
  if x m + x n = x r + x s then 0 else 1
private def pCA (x : Fin 4 → F) (m n r s : Fin 4) : F :=
  if x m + x n = x r + x s then -(x m + x n)
  else x m * x n - (x r + x s) * pDeltaPar x m n r s
private def pCB (x : Fin 4 → F) (m n r s : Fin 4) : F :=
  if x m + x n = x r + x s then 1 else pDeltaPar x m n r s

/-- The partition table `E*_π = pDB·α + pDA·β`. -/
private def pE (x α β : Fin 4 → F) (m n r s : Fin 4) : Fin 4 → F :=
  pDB x m n r s • α + pDA x m n r s • β

/-- Cubic with two roots: coefficient relations. -/
private theorem cubic_pair {C0 C1 C2 C3 u v : F} (huv : u ≠ v)
    (hu : C0 + C1 * u + C2 * u ^ 2 + C3 * u ^ 3 = 0)
    (hv : C0 + C1 * v + C2 * v ^ 2 + C3 * v ^ 3 = 0) :
    C1 = C3 * (u * v) - (C2 + C3 * (u + v)) * (u + v) ∧
      C0 = (C2 + C3 * (u + v)) * (u * v) := by
  have hC1 : C1 = C3 * (u * v) - (C2 + C3 * (u + v)) * (u + v) := by
    have hmul : (u - v) * (C1 - (C3 * (u * v) -
        (C2 + C3 * (u + v)) * (u + v))) = 0 := by
      linear_combination hu - hv
    have := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr huv)
    linear_combination this
  refine ⟨hC1, ?_⟩
  linear_combination hu - u * hC1

/-- Factorisation (Lemma 3): a matching line for the partition
`{m,n}|{r,s}` has `a = L·(pCA - pDA·t)`, `b = L·(pCB + pDB·t)`
for `L(t) = κt + λ`, in coefficient form. -/
private theorem factorisation (hx : Function.Injective x)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
    {ℓ : (F × F) × (F × F)}
    (h1 : ℓ ∈ Ev x α β θ m n) (h2 : ℓ ∈ Ev x α β θ r s) :
    ∃ κ lam : F,
      (gvCoeff θ α ℓ).1 = lam * pCA x m n r s ∧
      (gvCoeff θ α ℓ).2.1 = κ * pCA x m n r s - lam * pDA x m n r s ∧
      (gvCoeff θ α ℓ).2.2 = -κ * pDA x m n r s ∧
      (gvCoeff θ β ℓ).1 = lam * pCB x m n r s ∧
      (gvCoeff θ β ℓ).2.1 = κ * pCB x m n r s + lam * pDB x m n r s ∧
      (gvCoeff θ β ℓ).2.2 = κ * pDB x m n r s := by
  classical
  set A := gvCoeff θ α ℓ with hA
  set B := gvCoeff θ β ℓ with hB
  have hsum : x m + x n + x r + x s = x 0 + x 1 + x 2 + x 3 :=
    sum_x_of_distinct hmn hmr hms hnr hns hrs
  have hS : (x m + x n) + (x r + x s) = x 0 + x 1 + x 2 + x 3 := by
    linear_combination hsum
  -- `ψ_σ(t) = a(t) + (σ+t)b(t)` in coefficients.
  have hψ : ∀ σ t : F,
      (A.1 + σ * B.1) + (A.2.1 + σ * B.2.1 + B.1) * t +
          (A.2.2 + σ * B.2.2 + B.2.1) * t ^ 2 + B.2.2 * t ^ 3 =
        gv θ.1 θ.2 α (pt ℓ t).1 (pt ℓ t).2 +
          (σ + t) * gv θ.1 θ.2 β (pt ℓ t).1 (pt ℓ t).2 := by
    intro σ t
    rw [hA, hB, gv_pt, gv_pt]
    ring
  have hroot : ∀ (σ t : F) (k : Fin 4), (x 0 + x 1 + x 2 + x 3) - x k = σ + t →
      pt ℓ t ∈ Zs θ.1 θ.2 (tab x α β k) →
      (A.1 + σ * B.1) + (A.2.1 + σ * B.2.1 + B.1) * t +
          (A.2.2 + σ * B.2.2 + B.2.1) * t ^ 2 + B.2.2 * t ^ 3 = 0 := by
    intro σ t k hτ hmem
    rw [hψ]
    have h := mem_Zs.mp hmem
    rw [gv_tab, hτ] at h
    exact h
  obtain ⟨h1a, h1b⟩ := mem_Ev.mp h1
  obtain ⟨h2a, h2b⟩ := mem_Ev.mp h2
  have hr_m := hroot (x r + x s) (x m) n (by linear_combination -hsum) h1a
  have hr_n := hroot (x r + x s) (x n) m (by linear_combination -hsum) h1b
  have hr_r := hroot (x m + x n) (x r) s (by linear_combination -hsum) h2a
  have hr_s := hroot (x m + x n) (x s) r (by linear_combination -hsum) h2b
  obtain ⟨F1, F0⟩ := cubic_pair (hx.ne hmn) hr_m hr_n
  obtain ⟨G1, G0⟩ := cubic_pair (hx.ne hrs) hr_r hr_s
  -- Common `Λ = A₂ + B₁ + S·B₂`.
  set Λ := A.2.2 + B.2.1 + (x 0 + x 1 + x 2 + x 3) * B.2.2 with hΛdef
  have hΛF : (A.2.2 + (x r + x s) * B.2.2 + B.2.1) + B.2.2 * (x m + x n) = Λ := by
    rw [hΛdef]; linear_combination B.2.2 * hS
  have hΛG : (A.2.2 + (x m + x n) * B.2.2 + B.2.1) + B.2.2 * (x r + x s) = Λ := by
    rw [hΛdef]; linear_combination B.2.2 * hS
  rw [hΛF] at F1 F0
  rw [hΛG] at G1 G0
  by_cases hcol : x m + x n = x r + x s
  · -- Collision partition.
    have hp : x r * x s - x m * x n ≠ 0 := by
      intro hp
      have hfact : (x m - x r) * (x m - x s) = 0 := by
        linear_combination hp + x m * hcol
      rcases mul_eq_zero.mp hfact with h | h
      · exact hmr (hx (by linear_combination h))
      · exact hms (hx (by linear_combination h))
    have hb2 : B.2.2 = 0 := by
      have hmul : B.2.2 * (x r * x s - x m * x n) = 0 := by
        linear_combination -(G1 - F1) + (B.2.1 - Λ) * hcol
      exact (mul_eq_zero.mp hmul).resolve_right hp
    have hΛ0 : Λ = 0 := by
      have hmul : Λ * (x r * x s - x m * x n) = 0 := by
        linear_combination -(G0 - F0) + B.1 * hcol
      exact (mul_eq_zero.mp hmul).resolve_right hp
    refine ⟨B.2.1, B.1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [pDA, pDB, pCA, pCB, if_pos hcol]
    · linear_combination F0 + (x m * x n) * hΛ0 + B.1 * hcol
    · linear_combination F1 + (x m * x n) * hb2 - (x m + x n) * hΛ0 + B.2.1 * hcol
    · linear_combination hΛ0 - hΛdef - (x 0 + x 1 + x 2 + x 3) * hb2
    · ring
    · ring
    · rw [hb2]; ring
  · -- Non-collision partition.
    set δ := pDeltaPar x m n r s with hδdef
    have hδ : ((x m + x n) - (x r + x s)) * δ = x r * x s - x m * x n := by
      rw [hδdef, pDeltaPar]
      field_simp
    have hne : (x m + x n) - (x r + x s) ≠ 0 := sub_ne_zero.mpr hcol
    have hb1 : B.2.1 = B.2.2 * δ + Λ := by
      have hmul : ((x m + x n) - (x r + x s)) * (B.2.1 - (B.2.2 * δ + Λ)) = 0 := by
        linear_combination (G1 - F1) - B.2.2 * hδ
      have := (mul_eq_zero.mp hmul).resolve_left hne
      linear_combination this
    have hb0 : B.1 = Λ * δ := by
      have hmul : ((x m + x n) - (x r + x s)) * (B.1 - Λ * δ) = 0 := by
        linear_combination (G0 - F0) - Λ * hδ
      have := (mul_eq_zero.mp hmul).resolve_left hne
      linear_combination this
    refine ⟨B.2.2, Λ, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [pDA, pDB, pCA, pCB, if_neg hcol, ← hδdef]
    · linear_combination F0 - (x r + x s) * hb0
    · linear_combination F1 - (x r + x s) * hb1 - hb0 - Λ * hS
    · linear_combination -hΛdef - hb1
    · linear_combination hb0
    · linear_combination hb1
    · ring

/-- `Δ_π = pDB·pCA + pDA·pCB` (nonzero; `=1` for collision partitions). -/
private def pDelta (x : Fin 4 → F) (m n r s : Fin 4) : F :=
  pDB x m n r s * pCA x m n r s + pDA x m n r s * pCB x m n r s

private theorem pDelta_ne (hx : Function.Injective x)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s) :
    pDelta x m n r s ≠ 0 := by
  by_cases hcol : x m + x n = x r + x s
  · simp [pDelta, pDA, pDB, pCA, pCB, hcol]
  · set δ := pDeltaPar x m n r s with hδdef
    have hδ : ((x m + x n) - (x r + x s)) * δ = x r * x s - x m * x n := by
      rw [hδdef, pDeltaPar]
      field_simp
    have hS : (x m + x n) + (x r + x s) = x 0 + x 1 + x 2 + x 3 := by
      have hsum := sum_x_of_distinct (x := x) hmn hmr hms hnr hns hrs
      linear_combination hsum
    have hform : pDelta x m n r s = (δ + x m) * (δ + x n) := by
      simp only [pDelta, pDA, pDB, pCA, pCB, if_neg hcol, ← hδdef]
      linear_combination -δ * hS
    rw [hform]
    apply mul_ne_zero
    · intro hδm
      have hfact : (x r - x m) * (x s - x m) = 0 := by
        linear_combination -hδ + ((x m + x n) - (x r + x s)) * hδm
      rcases mul_eq_zero.mp hfact with h | h
      · exact hmr (hx (by linear_combination -h))
      · exact hms (hx (by linear_combination -h))
    · intro hδn
      have hfact : (x r - x n) * (x s - x n) = 0 := by
        linear_combination -hδ + ((x m + x n) - (x r + x s)) * hδn
      rcases mul_eq_zero.mp hfact with h | h
      · exact hnr (hx (by linear_combination -h))
      · exact hns (hx (by linear_combination -h))

private theorem pDA_pDB_ne {m n r s : Fin 4} :
    ¬ (pDA x m n r s = 0 ∧ pDB x m n r s = 0) := by
  by_cases hcol : x m + x n = x r + x s <;>
    simp [pDA, pDB, hcol]

private theorem pE_ne (h : Ind α β) {m n r s : Fin 4} :
    pE x α β m n r s ≠ 0 := by
  rw [pE]
  apply h.combo_ne_zero
  by_cases hcol : x m + x n = x r + x s
  · right; simp [pDA, hcol]
  · left; simp [pDB, hcol]

private theorem rr_pE {m n r s : Fin 4} :
    rr θ.1 θ.2 (pE x α β m n r s) =
      pDB x m n r s * rr θ.1 θ.2 α + pDA x m n r s * rr θ.1 θ.2 β :=
  rr_combo θ _ _
private theorem Ac_pE {m n r s : Fin 4} :
    Ac θ (pE x α β m n r s) =
      pDB x m n r s * Ac θ α + pDA x m n r s * Ac θ β :=
  Ac_combo θ _ _
private theorem Bc_pE {m n r s : Fin 4} :
    Bc θ (pE x α β m n r s) =
      pDB x m n r s * Bc θ α + pDA x m n r s * Bc θ β :=
  Bc_combo θ _ _

/-- Base points lie in the partition-table conic. -/
private theorem BLs_subset_pE {m n r s : Fin 4} :
    BLs θ α β ⊆ Zs θ.1 θ.2 (pE x α β m n r s) := by
  intro y hy
  rw [mem_BLs] at hy
  rw [mem_Zs, pE, gv_combo, hy.1, hy.2]
  ring

/-- If `R_π = A* = B* = 0` then the base locus is empty. -/
private theorem BLs_eq_empty_of_pE (h : Ind α β) {m n r s : Fin 4}
    (hR : rr θ.1 θ.2 (pE x α β m n r s) = 0)
    (hA : Ac θ (pE x α β m n r s) = 0) (hB : Bc θ (pE x α β m n r s) = 0) :
    BLs θ α β = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  have hyE := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy
  rw [mem_Zs, gv_expand, hR, hA, hB] at hyE
  simp only [zero_mul, add_zero, zero_add] at hyE
  exact pE_ne h (emp_e3 ⟨hA, hB, hR⟩ hyE)

attribute [local instance] Classical.propDecidable in
/-- Non-axis points on the Type I conic `A v₁ + B v₂ = C v₁v₂`, `C ≠ 0`. -/
private theorem conic_count {A B C : F} (hC : C ≠ 0) :
    #(univ.filter fun v : F × F =>
        v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ A * v.1 + B * v.2 = C * v.1 * v.2) ≤
      if A ≠ 0 ∧ B ≠ 0 then Fintype.card F - 2
      else if A = 0 ∧ B = 0 then 0 else Fintype.card F - 1 := by
  by_cases hAB : A ≠ 0 ∧ B ≠ 0
  · rw [if_pos hAB]
    refine (Finset.card_le_card_of_injOn (t := (univ.erase (0 : F)).erase (B / C))
      Prod.fst ?_ ?_).trans ?_
    · intro v hv
      have hv := (Finset.mem_filter.mp hv).2
      have hv1 : v.1 ≠ B / C := by
        intro heq
        apply hAB.1
        have : A * v.1 = 0 := by
          have h2 : C * v.1 = B := by
            rw [heq]; field_simp
          linear_combination hv.2.2 + v.2 * h2
        exact (mul_eq_zero.mp this).resolve_right hv.1
      exact Finset.mem_erase.mpr ⟨hv1, Finset.mem_erase.mpr
        ⟨hv.1, Finset.mem_univ _⟩⟩
    · intro v hv w hw hvw
      have hv := (Finset.mem_filter.mp hv).2
      have hw := (Finset.mem_filter.mp hw).2
      refine Prod.ext hvw ?_
      have hcoeff : B - C * v.1 ≠ 0 := by
        intro hc
        have hv1 : v.1 = B / C := by
          field_simp
          linear_combination -hc
        have : A * v.1 = 0 := by
          have h2 : C * v.1 = B := by
            rw [hv1]; field_simp
          linear_combination hv.2.2 + v.2 * h2
        exact hAB.1 ((mul_eq_zero.mp this).resolve_right hv.1)
      have hmul : (B - C * v.1) * (v.2 - w.2) = 0 := by
        linear_combination hv.2.2 - hw.2.2 - (A - C * w.2) * hvw
      have := (mul_eq_zero.mp hmul).resolve_left hcoeff
      linear_combination this
    · have hBC : B / C ∈ univ.erase (0 : F) :=
        Finset.mem_erase.mpr ⟨div_ne_zero hAB.2 hC, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hBC,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      have : 1 ≤ Fintype.card F := Fintype.card_pos
      omega
  · rw [if_neg hAB]
    by_cases h00 : A = 0 ∧ B = 0
    · rw [if_pos h00]
      have hempty : (univ.filter fun v : F × F =>
          v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ A * v.1 + B * v.2 = C * v.1 * v.2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hv := (Finset.mem_filter.mp hv).2
        rw [h00.1, h00.2] at hv
        simp only [zero_mul, add_zero] at hv
        exact hv.1 ((mul_eq_zero.mp ((mul_eq_zero.mp hv.2.2.symm).resolve_right hv.2.1)).resolve_left hC)
      rw [hempty]
      simp
    · rw [if_neg h00]
      by_cases hA : A = 0
      · have hB : B ≠ 0 := fun hB => h00 ⟨hA, hB⟩
        refine (Finset.card_le_card_of_injOn (t := univ.erase (0 : F))
          Prod.snd ?_ ?_).trans ?_
        · intro v hv
          have hv := (Finset.mem_filter.mp hv).2
          exact Finset.mem_erase.mpr ⟨hv.2.1, Finset.mem_univ _⟩
        · intro v hv w hw hvw
          have hv := (Finset.mem_filter.mp hv).2
          have hw := (Finset.mem_filter.mp hw).2
          refine Prod.ext ?_ hvw
          have hv1 : v.1 = B / C := by
            rw [hA] at hv
            simp only [zero_mul, zero_add] at hv
            have : B = C * v.1 := by
              have hmul : (B - C * v.1) * v.2 = 0 := by
                linear_combination hv.2.2
              have := (mul_eq_zero.mp hmul).resolve_right hv.2.1
              linear_combination this
            field_simp
            linear_combination -this
          have hw1 : w.1 = B / C := by
            rw [hA] at hw
            simp only [zero_mul, zero_add] at hw
            have : B = C * w.1 := by
              have hmul : (B - C * w.1) * w.2 = 0 := by
                linear_combination hw.2.2
              have := (mul_eq_zero.mp hmul).resolve_right hw.2.1
              linear_combination this
            field_simp
            linear_combination -this
          rw [hv1, hw1]
        · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      · have hB : B = 0 := by
          by_contra hB
          exact hAB ⟨hA, hB⟩
        refine (Finset.card_le_card_of_injOn (t := univ.erase (0 : F))
          Prod.fst ?_ ?_).trans ?_
        · intro v hv
          have hv := (Finset.mem_filter.mp hv).2
          exact Finset.mem_erase.mpr ⟨hv.1, Finset.mem_univ _⟩
        · intro v hv w hw hvw
          have hv := (Finset.mem_filter.mp hv).2
          have hw := (Finset.mem_filter.mp hw).2
          refine Prod.ext hvw ?_
          have hv2 : v.2 = A / C := by
            rw [hB] at hv
            simp only [zero_mul, add_zero] at hv
            have : A = C * v.2 := by
              have hmul : (A - C * v.2) * v.1 = 0 := by
                linear_combination hv.2.2
              have := (mul_eq_zero.mp hmul).resolve_right hv.1
              linear_combination this
            field_simp
            linear_combination -this
          have hw2 : w.2 = A / C := by
            rw [hB] at hw
            simp only [zero_mul, add_zero] at hw
            have : A = C * w.2 := by
              have hmul : (A - C * w.2) * w.1 = 0 := by
                linear_combination hw.2.2
              have := (mul_eq_zero.mp hmul).resolve_right hw.1
              linear_combination this
            field_simp
            linear_combination -this
          rw [hv2, hw2]
        · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]

/-- `gvCoeff` is linear in the table. -/
private theorem gvCoeff_combo (θ : F × F) (a b : F) (ℓ : (F × F) × (F × F)) :
    gvCoeff θ (a • α + b • β) ℓ =
      (a * (gvCoeff θ α ℓ).1 + b * (gvCoeff θ β ℓ).1,
       a * (gvCoeff θ α ℓ).2.1 + b * (gvCoeff θ β ℓ).2.1,
       a * (gvCoeff θ α ℓ).2.2 + b * (gvCoeff θ β ℓ).2.2) := by
  unfold gvCoeff
  rw [gv_combo, rr_combo, Ac_combo, Bc_combo]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- Factorisation coefficient identities for a matching line. -/
private def FactIds (x α β : Fin 4 → F) (θ : F × F) (m n r s : Fin 4)
    (κ lam : F) (ℓ : (F × F) × (F × F)) : Prop :=
  (gvCoeff θ α ℓ).1 = lam * pCA x m n r s ∧
  (gvCoeff θ α ℓ).2.1 = κ * pCA x m n r s - lam * pDA x m n r s ∧
  (gvCoeff θ α ℓ).2.2 = -κ * pDA x m n r s ∧
  (gvCoeff θ β ℓ).1 = lam * pCB x m n r s ∧
  (gvCoeff θ β ℓ).2.1 = κ * pCB x m n r s + lam * pDB x m n r s ∧
  (gvCoeff θ β ℓ).2.2 = κ * pDB x m n r s

/-- Type I matching lines (`κ ≠ 0`). -/
private def typeISet (x α β : Fin 4 → F) (θ : F × F) (m n r s : Fin 4)
    (κf : (F × F) × (F × F) → F) : Finset ((F × F) × (F × F)) :=
  (Ev x α β θ m n ∩ Ev x α β θ r s).filter fun ℓ => κf ℓ ≠ 0

/-- Horizontal Type II matching lines (`κ = 0`, `λ ≠ 0`, `v₂ = 0`). -/
private def typeHSet (x α β : Fin 4 → F) (θ : F × F) (m n r s : Fin 4)
    (κf lamf : (F × F) × (F × F) → F) : Finset ((F × F) × (F × F)) :=
  (Ev x α β θ m n ∩ Ev x α β θ r s).filter fun ℓ =>
    κf ℓ = 0 ∧ lamf ℓ ≠ 0 ∧ ℓ.2.2 = 0

/-- Vertical Type II matching lines (`κ = 0`, `λ ≠ 0`, `v₁ = 0`). -/
private def typeVSet (x α β : Fin 4 → F) (θ : F × F) (m n r s : Fin 4)
    (κf lamf : (F × F) × (F × F) → F) : Finset ((F × F) × (F × F)) :=
  (Ev x α β θ m n ∩ Ev x α β θ r s).filter fun ℓ =>
    κf ℓ = 0 ∧ lamf ℓ ≠ 0 ∧ ℓ.1.2 = 0

/-- Combo-table coefficients of a matching line:
`(λΔ_π, κΔ_π, 0)`. -/
private theorem gvCoeff_pE_of_factIds {m n r s : Fin 4} {κ lam : F}
    {ℓ : (F × F) × (F × F)} (hids : FactIds x α β θ m n r s κ lam ℓ) :
    (gvCoeff θ (pE x α β m n r s) ℓ).1 = lam * pDelta x m n r s ∧
    (gvCoeff θ (pE x α β m n r s) ℓ).2.1 = κ * pDelta x m n r s ∧
    (gvCoeff θ (pE x α β m n r s) ℓ).2.2 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hids
  have hcoeff : gvCoeff θ (pE x α β m n r s) ℓ =
      (pDB x m n r s * (gvCoeff θ α ℓ).1 + pDA x m n r s * (gvCoeff θ β ℓ).1,
       pDB x m n r s * (gvCoeff θ α ℓ).2.1 +
         pDA x m n r s * (gvCoeff θ β ℓ).2.1,
       pDB x m n r s * (gvCoeff θ α ℓ).2.2 +
         pDA x m n r s * (gvCoeff θ β ℓ).2.2) := gvCoeff_combo θ _ _ ℓ
  rw [hcoeff]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h1, h2, h3, h4, h5, h6] <;>
    first | (unfold pDelta; ring) | ring

attribute [local instance] Classical.propDecidable in
/-- Horizontal Type II bound (Lemma 4, axis family). -/
private theorem card_typeH_le (hx : Function.Injective x) (hInd : Ind α β)
    (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
    (κf lamf : (F × F) × (F × F) → F)
    (hids : ∀ ℓ ∈ Ev x α β θ m n ∩ Ev x α β θ r s,
      FactIds x α β θ m n r s (κf ℓ) (lamf ℓ) ℓ) :
    #(typeHSet x α β θ m n r s κf lamf) ≤ Fintype.card F - 1 ∧
    (rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 →
      #(typeHSet x α β θ m n r s κf lamf) ≤ 1) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Ac θ (pE x α β m n r s) ≠ 0 →
      #(typeHSet x α β θ m n r s κf lamf) = 0) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Ac θ (pE x α β m n r s) = 0 →
      Bc θ (pE x α β m n r s) ≠ 0 → 1 ≤ #(BLs θ α β) →
      #(typeHSet x α β θ m n r s κf lamf) ≤ Fintype.card F - 2) := by
  classical
  set R := rr θ.1 θ.2 (pE x α β m n r s) with hRdef
  set Astar := Ac θ (pE x α β m n r s) with hAdef
  set Bstar := Bc θ (pE x α β m n r s) with hBdef
  set Δ := pDelta x m n r s with hΔdef
  have hΔne : Δ ≠ 0 := pDelta_ne hx hmn hmr hms hnr hns hrs
  -- Per-line facts.
  have hfact : ∀ ℓ ∈ typeHSet x α β θ m n r s κf lamf,
      ℓ.1.2 ≠ 0 ∧ R * ℓ.2.1 + Astar = 0 ∧
        Bstar * ℓ.2.1 + (pE x α β m n r s) 3 = lamf ℓ * Δ ∧
        ¬ (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α = 0 ∧
          rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β = 0) := by
    intro ℓ hℓ
    obtain ⟨hℓI, hκ, hlam, hv2⟩ := Finset.mem_filter.mp hℓ
    have ids := hids ℓ hℓI
    obtain ⟨hc0, hc1, -⟩ := gvCoeff_pE_of_factIds ids
    obtain ⟨ha0, ha1, -, hb0, hb1, -⟩ := ids
    have hv1 : ℓ.1.2 ≠ 0 := by
      intro hv1
      have ha1' : (gvCoeff θ α ℓ).2.1 = 0 := by
        unfold gvCoeff; simp [hv1, hv2]
      have hb1' : (gvCoeff θ β ℓ).2.1 = 0 := by
        unfold gvCoeff; simp [hv1, hv2]
      rw [ha1', hκ] at ha1
      rw [hb1', hκ] at hb1
      simp only [zero_mul, zero_sub, zero_add] at ha1 hb1
      have hDA : pDA x m n r s = 0 :=
        (mul_eq_zero.mp (show lamf ℓ * pDA x m n r s = 0 by
          linear_combination ha1)).resolve_left hlam
      have hDB : pDB x m n r s = 0 :=
        (mul_eq_zero.mp hb1.symm).resolve_left hlam
      exact pDA_pDB_ne ⟨hDA, hDB⟩
    have hRu : R * ℓ.2.1 + Astar = 0 := by
      have h : (R * ℓ.2.1 + Astar) * ℓ.1.2 = 0 := by
        have hc1' := hc1
        unfold gvCoeff at hc1'
        simp only [← hRdef, ← hAdef, ← hBdef] at hc1'
        rw [hκ] at hc1'
        simp only [zero_mul] at hc1'
        linear_combination hc1' - (R * ℓ.1.1 + Bstar) * hv2
      exact (mul_eq_zero.mp h).resolve_right hv1
    have hB : Bstar * ℓ.2.1 + (pE x α β m n r s) 3 = lamf ℓ * Δ := by
      have hc0' := hc0
      unfold gvCoeff at hc0'
      simp only [← hRdef, ← hAdef, ← hBdef] at hc0'
      rw [gv_expand] at hc0'
      linear_combination hc0' - ℓ.1.1 * hRu
    have hD : ¬ (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α = 0 ∧
        rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β = 0) := by
      rintro ⟨hDα, hDβ⟩
      have ha1' : ℓ.1.2 * (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) =
          -lamf ℓ * pDA x m n r s := by
        have h := ha1
        unfold gvCoeff at h
        rw [hκ] at h
        simp only [zero_mul, zero_sub] at h
        linear_combination h - (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) * hv2
      have hb1' : ℓ.1.2 * (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) =
          lamf ℓ * pDB x m n r s := by
        have h := hb1
        unfold gvCoeff at h
        rw [hκ] at h
        simp only [zero_mul, zero_add] at h
        linear_combination h - (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) * hv2
      rw [hDα] at ha1'
      rw [hDβ] at hb1'
      simp only [mul_zero] at ha1' hb1'
      have hDA : pDA x m n r s = 0 :=
        (mul_eq_zero.mp (show lamf ℓ * pDA x m n r s = 0 by
          linear_combination ha1')).resolve_left hlam
      have hDB : pDB x m n r s = 0 :=
        (mul_eq_zero.mp hb1'.symm).resolve_left hlam
      exact pDA_pDB_ne ⟨hDA, hDB⟩
    exact ⟨hv1, hRu, hB, hD⟩
  -- A horizontal Type II line is determined by `u₂`.
  have hinj : Set.InjOn (fun ℓ : (F × F) × (F × F) => ℓ.2.1)
      (typeHSet x α β θ m n r s κf lamf) := by
    intro ℓ hℓ ℓ' hℓ' hu
    have hu : ℓ.2.1 = ℓ'.2.1 := hu
    obtain ⟨hℓI, hκ, hlam, hv2⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hℓI', hκ', hlam', hv2'⟩ := Finset.mem_filter.mp hℓ'
    have ids := hids ℓ hℓI
    have ids' := hids ℓ' hℓI'
    obtain ⟨ha0, ha1, -, hb0, hb1, -⟩ := ids
    obtain ⟨ha0', ha1', -, hb0', hb1', -⟩ := ids'
    obtain ⟨-, -, hB, hD⟩ := hfact ℓ hℓ
    obtain ⟨-, -, hB', -⟩ := hfact ℓ' hℓ'
    have hlam_eq : lamf ℓ = lamf ℓ' := by
      have h : lamf ℓ * Δ = lamf ℓ' * Δ := by
        rw [← hB, ← hB', hu]
      exact (mul_right_cancel₀ hΔne h)
    have ha1'' : ℓ.1.2 * (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) =
        -lamf ℓ * pDA x m n r s := by
      have h := ha1
      unfold gvCoeff at h
      rw [hκ] at h
      simp only [zero_mul, zero_sub] at h
      linear_combination h - (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) * hv2
    have ha1b : ℓ'.1.2 * (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) =
        -lamf ℓ * pDA x m n r s := by
      have h := ha1'
      unfold gvCoeff at h
      rw [hκ', ← hu, ← hlam_eq] at h
      simp only [zero_mul, zero_sub] at h
      linear_combination h - (rr θ.1 θ.2 α * ℓ'.1.1 + Bc θ α) * hv2'
    have hb1'' : ℓ.1.2 * (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) =
        lamf ℓ * pDB x m n r s := by
      have h := hb1
      unfold gvCoeff at h
      rw [hκ] at h
      simp only [zero_mul, zero_add] at h
      linear_combination h - (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) * hv2
    have hb1b : ℓ'.1.2 * (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) =
        lamf ℓ * pDB x m n r s := by
      have h := hb1'
      unfold gvCoeff at h
      rw [hκ', ← hu, ← hlam_eq] at h
      simp only [zero_mul, zero_add] at h
      linear_combination h - (rr θ.1 θ.2 β * ℓ'.1.1 + Bc θ β) * hv2'
    have ha0'' : ℓ.1.1 * (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) +
        (Bc θ α * ℓ.2.1 + α 3) = lamf ℓ * pCA x m n r s := by
      have h := ha0
      unfold gvCoeff at h
      rw [gv_expand] at h
      linear_combination h
    have ha0b : ℓ'.1.1 * (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) +
        (Bc θ α * ℓ.2.1 + α 3) = lamf ℓ * pCA x m n r s := by
      have h := ha0'
      unfold gvCoeff at h
      rw [gv_expand, ← hu, ← hlam_eq] at h
      linear_combination h
    have hb0'' : ℓ.1.1 * (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) +
        (Bc θ β * ℓ.2.1 + β 3) = lamf ℓ * pCB x m n r s := by
      have h := hb0
      unfold gvCoeff at h
      rw [gv_expand] at h
      linear_combination h
    have hb0b : ℓ'.1.1 * (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) +
        (Bc θ β * ℓ.2.1 + β 3) = lamf ℓ * pCB x m n r s := by
      have h := hb0'
      unfold gvCoeff at h
      rw [gv_expand, ← hu, ← hlam_eq] at h
      linear_combination h
    have hv1eq : ℓ.1.2 = ℓ'.1.2 := by
      by_cases hDα : rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α = 0
      · have hDβ : rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β ≠ 0 :=
          fun h => hD ⟨hDα, h⟩
        have hmul : (ℓ.1.2 - ℓ'.1.2) *
            (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) = 0 := by
          linear_combination hb1'' - hb1b
        have := (mul_eq_zero.mp hmul).resolve_right hDβ
        linear_combination this
      · have hmul : (ℓ.1.2 - ℓ'.1.2) *
            (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) = 0 := by
          linear_combination ha1'' - ha1b
        have := (mul_eq_zero.mp hmul).resolve_right hDα
        linear_combination this
    have hu1eq : ℓ.1.1 = ℓ'.1.1 := by
      by_cases hDα : rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α = 0
      · have hDβ : rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β ≠ 0 :=
          fun h => hD ⟨hDα, h⟩
        have hmul : (ℓ.1.1 - ℓ'.1.1) *
            (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) = 0 := by
          linear_combination hb0'' - hb0b
        have := (mul_eq_zero.mp hmul).resolve_right hDβ
        linear_combination this
      · have hmul : (ℓ.1.1 - ℓ'.1.1) *
            (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) = 0 := by
          linear_combination ha0'' - ha0b
        have := (mul_eq_zero.mp hmul).resolve_right hDα
        linear_combination this
    exact Prod.ext (Prod.ext hu1eq hv1eq) (Prod.ext hu (by rw [hv2, hv2']))
  -- Excluded parameter where both derivatives vanish (when `R = A* = 0`).
  have hexcl : R = 0 → Astar = 0 → ∃ e : F,
      rr θ.1 θ.2 α * e + Ac θ α = 0 ∧ rr θ.1 θ.2 β * e + Ac θ β = 0 := by
    intro hR hA
    have hDrel : ∀ u : F, pDB x m n r s * (rr θ.1 θ.2 α * u + Ac θ α) +
        pDA x m n r s * (rr θ.1 θ.2 β * u + Ac θ β) = R * u + Astar := by
      intro u
      rw [hRdef, hAdef, rr_pE, Ac_pE]
      ring
    by_cases hcol : x m + x n = x r + x s
    · have hrrβ : rr θ.1 θ.2 β = 0 := by
        have h := hR
        rw [hRdef, rr_pE] at h
        simp [pDA, pDB, hcol] at h
        exact h
      have hAcβ : Ac θ β = 0 := by
        have h := hA
        rw [hAdef, Ac_pE] at h
        simp [pDA, pDB, hcol] at h
        exact h
      have hrrα : rr θ.1 θ.2 α ≠ 0 := fun h => hR0 ⟨h, hrrβ⟩
      refine ⟨-Ac θ α / rr θ.1 θ.2 α, ?_, ?_⟩
      · field_simp; ring
      · rw [hrrβ, hAcβ]; ring
    · have hrrβ : rr θ.1 θ.2 β ≠ 0 := by
        intro hrrβ
        apply hR0
        constructor
        · have h := hR
          rw [hRdef, rr_pE, hrrβ] at h
          simp [pDB, hcol] at h
          exact h
        · exact hrrβ
      refine ⟨-Ac θ β / rr θ.1 θ.2 β, ?_, ?_⟩
      · have hrel := hDrel (-Ac θ β / rr θ.1 θ.2 β)
        rw [hR, hA] at hrel
        simp only [zero_mul, add_zero] at hrel
        have hDβ : rr θ.1 θ.2 β * (-Ac θ β / rr θ.1 θ.2 β) + Ac θ β = 0 := by
          field_simp; ring
        rw [hDβ] at hrel
        simp only [mul_zero, add_zero] at hrel
        have hpDB : pDB x m n r s = 1 := by simp [pDB, hcol]
        rw [hpDB] at hrel
        simpa using hrel
      · field_simp; ring
  have hsmall : R ≠ 0 → #(typeHSet x α β θ m n r s κf lamf) ≤ 1 := by
    intro hR
    refine Finset.card_le_one.mpr fun ℓ hℓ ℓ' hℓ' => ?_
    obtain ⟨-, hRu, -, -⟩ := hfact ℓ hℓ
    obtain ⟨-, hRu', -, -⟩ := hfact ℓ' hℓ'
    have hu : ℓ.2.1 = ℓ'.2.1 := by
      have hmul : R * (ℓ.2.1 - ℓ'.2.1) = 0 := by
        linear_combination hRu - hRu'
      have := (mul_eq_zero.mp hmul).resolve_left hR
      linear_combination this
    exact hinj hℓ hℓ' hu
  have hempty : R = 0 → Astar ≠ 0 →
      #(typeHSet x α β θ m n r s κf lamf) = 0 := by
    intro hR hA
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    obtain ⟨-, hRu, -, -⟩ := hfact ℓ hℓ
    rw [hR] at hRu
    simp only [zero_mul, zero_add] at hRu
    exact hA hRu
  refine ⟨?_, hsmall, hempty, ?_⟩
  · by_cases hR : R = 0
    · by_cases hA : Astar = 0
      · obtain ⟨e, heα, heβ⟩ := hexcl hR hA
        refine (Finset.card_le_card_of_injOn (t := univ.erase e)
          (fun ℓ => ℓ.2.1) ?_ ?_).trans ?_
        · intro ℓ hℓ
          obtain ⟨-, -, -, hD⟩ := hfact ℓ hℓ
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hu
          have hu : ℓ.2.1 = e := hu
          exact hD ⟨by rw [hu]; exact heα, by rw [hu]; exact heβ⟩
        · intro ℓ hℓ ℓ' hℓ' hu
          exact hinj hℓ hℓ' hu
        · rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
      · rw [hempty hR hA]
        omega
    · have := hsmall hR
      omega
  · intro hR hA hB hb
    obtain ⟨e2, he2α, he2β⟩ := hexcl hR hA
    set e1 := -(pE x α β m n r s) 3 / Bstar with he1def
    have he1 : Bstar * e1 + (pE x α β m n r s) 3 = 0 := by
      rw [he1def]; field_simp; ring
    have hne : e1 ≠ e2 := by
      intro he
      -- Distinctness: a common excluded value forces a horizontal line
      -- inside a hyperbola conic.
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < #(BLs θ α β))
      have hyE := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy
      have hy2 : y.2 = e2 := by
        rw [mem_Zs, gv_expand] at hyE
        simp only [← hRdef, ← hAdef, ← hBdef] at hyE
        have hRA : R * y.2 + Astar = 0 := by rw [hR, hA]; ring
        have h1 : Bstar * y.2 + (pE x α β m n r s) 3 = 0 := by
          linear_combination hyE - y.1 * hRA
        have h2 : Bstar * e2 + (pE x α β m n r s) 3 = 0 := by
          rw [← he]; exact he1
        have hmul : Bstar * (y.2 - e2) = 0 := by
          linear_combination h1 - h2
        have := (mul_eq_zero.mp hmul).resolve_left hB
        linear_combination this
      have hαline : ∀ p : F, gv θ.1 θ.2 α p e2 = 0 := by
        intro p
        have hyα := (mem_BLs.mp hy).1
        rw [gv_expand] at hyα ⊢
        linear_combination hyα + (p - y.1) * he2α -
          (rr θ.1 θ.2 α * y.1 + Bc θ α) * hy2
      have hβline : ∀ p : F, gv θ.1 θ.2 β p e2 = 0 := by
        intro p
        have hyβ := (mem_BLs.mp hy).2
        rw [gv_expand] at hyβ ⊢
        linear_combination hyβ + (p - y.1) * he2β -
          (rr θ.1 θ.2 β * y.1 + Bc θ β) * hy2
      obtain ⟨k, l, hkl, hdtk, hdtl⟩ := exists_two_dt_ne hndt
      obtain ⟨k, hkdt, hkrr⟩ := exists_dt_rr hx hR0 hkl hdtk hdtl
      have hsub : univ.image (fun p : F => (p, e2)) ⊆
          Zs θ.1 θ.2 (tab x α β k) := by
        intro z hz
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
        rw [mem_Zs, gv_tab, hαline p, hβline p]
        ring
      have hcard1 : #(univ.image (fun p : F => (p, e2))) = Fintype.card F := by
        rw [Finset.card_image_of_injective _ (fun p q h => congrArg Prod.fst h),
          Finset.card_univ]
      have hcard2 : #(Zs θ.1 θ.2 (tab x α β k)) = Fintype.card F - 1 :=
        Zs_hyp hkrr hkdt
      have := Finset.card_le_card hsub
      omega
    refine (Finset.card_le_card_of_injOn (t := (univ.erase e1).erase e2)
      (fun ℓ => ℓ.2.1) ?_ ?_).trans ?_
    · intro ℓ hℓ
      obtain ⟨hℓI, hκ, hlam, hv2⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨-, -, hBℓ, hD⟩ := hfact ℓ hℓ
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · intro hu
        have hu : ℓ.2.1 = e2 := hu
        exact hD ⟨by rw [hu]; exact he2α, by rw [hu]; exact he2β⟩
      · intro hu
        have hu : ℓ.2.1 = e1 := hu
        have hne0 : Bstar * ℓ.2.1 + (pE x α β m n r s) 3 ≠ 0 := by
          rw [hBℓ]
          exact mul_ne_zero hlam hΔne
        rw [hu] at hne0
        exact hne0 he1
    · intro ℓ hℓ ℓ' hℓ' hu
      exact hinj hℓ hℓ' hu
    · have he2mem : e2 ∈ univ.erase e1 :=
        Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem he2mem,
        Finset.card_erase_of_mem (Finset.mem_univ e1), Finset.card_univ]
      omega

/-- Vertical Type II bound (Lemma 4, axis family). -/
private theorem card_typeV_le (hx : Function.Injective x) (hInd : Ind α β)
    (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
    (κf lamf : (F × F) × (F × F) → F)
    (hids : ∀ ℓ ∈ Ev x α β θ m n ∩ Ev x α β θ r s,
      FactIds x α β θ m n r s (κf ℓ) (lamf ℓ) ℓ) :
    #(typeVSet x α β θ m n r s κf lamf) ≤ Fintype.card F - 1 ∧
    (rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 →
      #(typeVSet x α β θ m n r s κf lamf) ≤ 1) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Bc θ (pE x α β m n r s) ≠ 0 →
      #(typeVSet x α β θ m n r s κf lamf) = 0) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Bc θ (pE x α β m n r s) = 0 →
      Ac θ (pE x α β m n r s) ≠ 0 → 1 ≤ #(BLs θ α β) →
      #(typeVSet x α β θ m n r s κf lamf) ≤ Fintype.card F - 2) := by
  classical
  set R := rr θ.1 θ.2 (pE x α β m n r s) with hRdef
  set Astar := Ac θ (pE x α β m n r s) with hAdef
  set Bstar := Bc θ (pE x α β m n r s) with hBdef
  set Δ := pDelta x m n r s with hΔdef
  have hΔne : Δ ≠ 0 := pDelta_ne hx hmn hmr hms hnr hns hrs
  -- Per-line facts.
  have hfact : ∀ ℓ ∈ typeVSet x α β θ m n r s κf lamf,
      ℓ.2.2 ≠ 0 ∧ R * ℓ.1.1 + Bstar = 0 ∧
        Astar * ℓ.1.1 + (pE x α β m n r s) 3 = lamf ℓ * Δ ∧
        ¬ (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α = 0 ∧
          rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β = 0) := by
    intro ℓ hℓ
    obtain ⟨hℓI, hκ, hlam, hv2⟩ := Finset.mem_filter.mp hℓ
    have ids := hids ℓ hℓI
    obtain ⟨hc0, hc1, -⟩ := gvCoeff_pE_of_factIds ids
    obtain ⟨ha0, ha1, -, hb0, hb1, -⟩ := ids
    have hv1 : ℓ.2.2 ≠ 0 := by
      intro hv1
      have ha1' : (gvCoeff θ α ℓ).2.1 = 0 := by
        unfold gvCoeff; simp [hv1, hv2]
      have hb1' : (gvCoeff θ β ℓ).2.1 = 0 := by
        unfold gvCoeff; simp [hv1, hv2]
      rw [ha1', hκ] at ha1
      rw [hb1', hκ] at hb1
      simp only [zero_mul, zero_sub, zero_add] at ha1 hb1
      have hDA : pDA x m n r s = 0 :=
        (mul_eq_zero.mp (show lamf ℓ * pDA x m n r s = 0 by
          linear_combination ha1)).resolve_left hlam
      have hDB : pDB x m n r s = 0 :=
        (mul_eq_zero.mp hb1.symm).resolve_left hlam
      exact pDA_pDB_ne ⟨hDA, hDB⟩
    have hRu : R * ℓ.1.1 + Bstar = 0 := by
      have h : (R * ℓ.1.1 + Bstar) * ℓ.2.2 = 0 := by
        have hc1' := hc1
        unfold gvCoeff at hc1'
        simp only [← hRdef, ← hAdef, ← hBdef] at hc1'
        rw [hκ] at hc1'
        simp only [zero_mul] at hc1'
        linear_combination hc1' - (R * ℓ.2.1 + Astar) * hv2
      exact (mul_eq_zero.mp h).resolve_right hv1
    have hB : Astar * ℓ.1.1 + (pE x α β m n r s) 3 = lamf ℓ * Δ := by
      have hc0' := hc0
      unfold gvCoeff at hc0'
      simp only [← hRdef, ← hAdef, ← hBdef] at hc0'
      rw [gv_expand] at hc0'
      linear_combination hc0' - ℓ.2.1 * hRu
    have hD : ¬ (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α = 0 ∧
        rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β = 0) := by
      rintro ⟨hDα, hDβ⟩
      have ha1' : ℓ.2.2 * (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) =
          -lamf ℓ * pDA x m n r s := by
        have h := ha1
        unfold gvCoeff at h
        rw [hκ] at h
        simp only [zero_mul, zero_sub] at h
        linear_combination h - (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) * hv2
      have hb1' : ℓ.2.2 * (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) =
          lamf ℓ * pDB x m n r s := by
        have h := hb1
        unfold gvCoeff at h
        rw [hκ] at h
        simp only [zero_mul, zero_add] at h
        linear_combination h - (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) * hv2
      rw [hDα] at ha1'
      rw [hDβ] at hb1'
      simp only [mul_zero] at ha1' hb1'
      have hDA : pDA x m n r s = 0 :=
        (mul_eq_zero.mp (show lamf ℓ * pDA x m n r s = 0 by
          linear_combination ha1')).resolve_left hlam
      have hDB : pDB x m n r s = 0 :=
        (mul_eq_zero.mp hb1'.symm).resolve_left hlam
      exact pDA_pDB_ne ⟨hDA, hDB⟩
    exact ⟨hv1, hRu, hB, hD⟩
  -- A horizontal Type II line is determined by `u₁`.
  have hinj : Set.InjOn (fun ℓ : (F × F) × (F × F) => ℓ.1.1)
      (typeVSet x α β θ m n r s κf lamf) := by
    intro ℓ hℓ ℓ' hℓ' hu
    have hu : ℓ.1.1 = ℓ'.1.1 := hu
    obtain ⟨hℓI, hκ, hlam, hv2⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hℓI', hκ', hlam', hv2'⟩ := Finset.mem_filter.mp hℓ'
    have ids := hids ℓ hℓI
    have ids' := hids ℓ' hℓI'
    obtain ⟨ha0, ha1, -, hb0, hb1, -⟩ := ids
    obtain ⟨ha0', ha1', -, hb0', hb1', -⟩ := ids'
    obtain ⟨-, -, hB, hD⟩ := hfact ℓ hℓ
    obtain ⟨-, -, hB', -⟩ := hfact ℓ' hℓ'
    have hlam_eq : lamf ℓ = lamf ℓ' := by
      have h : lamf ℓ * Δ = lamf ℓ' * Δ := by
        rw [← hB, ← hB', hu]
      exact (mul_right_cancel₀ hΔne h)
    have ha1'' : ℓ.2.2 * (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) =
        -lamf ℓ * pDA x m n r s := by
      have h := ha1
      unfold gvCoeff at h
      rw [hκ] at h
      simp only [zero_mul, zero_sub] at h
      linear_combination h - (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) * hv2
    have ha1b : ℓ'.2.2 * (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) =
        -lamf ℓ * pDA x m n r s := by
      have h := ha1'
      unfold gvCoeff at h
      rw [hκ', ← hu, ← hlam_eq] at h
      simp only [zero_mul, zero_sub] at h
      linear_combination h - (rr θ.1 θ.2 α * ℓ'.2.1 + Ac θ α) * hv2'
    have hb1'' : ℓ.2.2 * (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) =
        lamf ℓ * pDB x m n r s := by
      have h := hb1
      unfold gvCoeff at h
      rw [hκ] at h
      simp only [zero_mul, zero_add] at h
      linear_combination h - (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) * hv2
    have hb1b : ℓ'.2.2 * (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) =
        lamf ℓ * pDB x m n r s := by
      have h := hb1'
      unfold gvCoeff at h
      rw [hκ', ← hu, ← hlam_eq] at h
      simp only [zero_mul, zero_add] at h
      linear_combination h - (rr θ.1 θ.2 β * ℓ'.2.1 + Ac θ β) * hv2'
    have ha0'' : ℓ.2.1 * (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) +
        (Ac θ α * ℓ.1.1 + α 3) = lamf ℓ * pCA x m n r s := by
      have h := ha0
      unfold gvCoeff at h
      rw [gv_expand] at h
      linear_combination h
    have ha0b : ℓ'.2.1 * (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) +
        (Ac θ α * ℓ.1.1 + α 3) = lamf ℓ * pCA x m n r s := by
      have h := ha0'
      unfold gvCoeff at h
      rw [gv_expand, ← hu, ← hlam_eq] at h
      linear_combination h
    have hb0'' : ℓ.2.1 * (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) +
        (Ac θ β * ℓ.1.1 + β 3) = lamf ℓ * pCB x m n r s := by
      have h := hb0
      unfold gvCoeff at h
      rw [gv_expand] at h
      linear_combination h
    have hb0b : ℓ'.2.1 * (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) +
        (Ac θ β * ℓ.1.1 + β 3) = lamf ℓ * pCB x m n r s := by
      have h := hb0'
      unfold gvCoeff at h
      rw [gv_expand, ← hu, ← hlam_eq] at h
      linear_combination h
    have hv1eq : ℓ.2.2 = ℓ'.2.2 := by
      by_cases hDα : rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α = 0
      · have hDβ : rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β ≠ 0 :=
          fun h => hD ⟨hDα, h⟩
        have hmul : (ℓ.2.2 - ℓ'.2.2) *
            (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) = 0 := by
          linear_combination hb1'' - hb1b
        have := (mul_eq_zero.mp hmul).resolve_right hDβ
        linear_combination this
      · have hmul : (ℓ.2.2 - ℓ'.2.2) *
            (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) = 0 := by
          linear_combination ha1'' - ha1b
        have := (mul_eq_zero.mp hmul).resolve_right hDα
        linear_combination this
    have hu1eq : ℓ.2.1 = ℓ'.2.1 := by
      by_cases hDα : rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α = 0
      · have hDβ : rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β ≠ 0 :=
          fun h => hD ⟨hDα, h⟩
        have hmul : (ℓ.2.1 - ℓ'.2.1) *
            (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) = 0 := by
          linear_combination hb0'' - hb0b
        have := (mul_eq_zero.mp hmul).resolve_right hDβ
        linear_combination this
      · have hmul : (ℓ.2.1 - ℓ'.2.1) *
            (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) = 0 := by
          linear_combination ha0'' - ha0b
        have := (mul_eq_zero.mp hmul).resolve_right hDα
        linear_combination this
    exact Prod.ext (Prod.ext hu (by rw [hv2, hv2'])) (Prod.ext hu1eq hv1eq)
  -- Excluded parameter where both derivatives vanish (when `R = A* = 0`).
  have hexcl : R = 0 → Bstar = 0 → ∃ e : F,
      rr θ.1 θ.2 α * e + Bc θ α = 0 ∧ rr θ.1 θ.2 β * e + Bc θ β = 0 := by
    intro hR hA
    have hDrel : ∀ u : F, pDB x m n r s * (rr θ.1 θ.2 α * u + Bc θ α) +
        pDA x m n r s * (rr θ.1 θ.2 β * u + Bc θ β) = R * u + Bstar := by
      intro u
      rw [hRdef, hBdef, rr_pE, Bc_pE]
      ring
    by_cases hcol : x m + x n = x r + x s
    · have hrrβ : rr θ.1 θ.2 β = 0 := by
        have h := hR
        rw [hRdef, rr_pE] at h
        simp [pDA, pDB, hcol] at h
        exact h
      have hBcβ : Bc θ β = 0 := by
        have h := hA
        rw [hBdef, Bc_pE] at h
        simp [pDA, pDB, hcol] at h
        exact h
      have hrrα : rr θ.1 θ.2 α ≠ 0 := fun h => hR0 ⟨h, hrrβ⟩
      refine ⟨-Bc θ α / rr θ.1 θ.2 α, ?_, ?_⟩
      · field_simp; ring
      · rw [hrrβ, hBcβ]; ring
    · have hrrβ : rr θ.1 θ.2 β ≠ 0 := by
        intro hrrβ
        apply hR0
        constructor
        · have h := hR
          rw [hRdef, rr_pE, hrrβ] at h
          simp [pDB, hcol] at h
          exact h
        · exact hrrβ
      refine ⟨-Bc θ β / rr θ.1 θ.2 β, ?_, ?_⟩
      · have hrel := hDrel (-Bc θ β / rr θ.1 θ.2 β)
        rw [hR, hA] at hrel
        simp only [zero_mul, add_zero] at hrel
        have hDβ : rr θ.1 θ.2 β * (-Bc θ β / rr θ.1 θ.2 β) + Bc θ β = 0 := by
          field_simp; ring
        rw [hDβ] at hrel
        simp only [mul_zero, add_zero] at hrel
        have hpDB : pDB x m n r s = 1 := by simp [pDB, hcol]
        rw [hpDB] at hrel
        simpa using hrel
      · field_simp; ring
  have hsmall : R ≠ 0 → #(typeVSet x α β θ m n r s κf lamf) ≤ 1 := by
    intro hR
    refine Finset.card_le_one.mpr fun ℓ hℓ ℓ' hℓ' => ?_
    obtain ⟨-, hRu, -, -⟩ := hfact ℓ hℓ
    obtain ⟨-, hRu', -, -⟩ := hfact ℓ' hℓ'
    have hu : ℓ.1.1 = ℓ'.1.1 := by
      have hmul : R * (ℓ.1.1 - ℓ'.1.1) = 0 := by
        linear_combination hRu - hRu'
      have := (mul_eq_zero.mp hmul).resolve_left hR
      linear_combination this
    exact hinj hℓ hℓ' hu
  have hempty : R = 0 → Bstar ≠ 0 →
      #(typeVSet x α β θ m n r s κf lamf) = 0 := by
    intro hR hA
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    obtain ⟨-, hRu, -, -⟩ := hfact ℓ hℓ
    rw [hR] at hRu
    simp only [zero_mul, zero_add] at hRu
    exact hA hRu
  refine ⟨?_, hsmall, hempty, ?_⟩
  · by_cases hR : R = 0
    · by_cases hA : Bstar = 0
      · obtain ⟨e, heα, heβ⟩ := hexcl hR hA
        refine (Finset.card_le_card_of_injOn (t := univ.erase e)
          (fun ℓ => ℓ.1.1) ?_ ?_).trans ?_
        · intro ℓ hℓ
          obtain ⟨-, -, -, hD⟩ := hfact ℓ hℓ
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hu
          have hu : ℓ.1.1 = e := hu
          exact hD ⟨by rw [hu]; exact heα, by rw [hu]; exact heβ⟩
        · intro ℓ hℓ ℓ' hℓ' hu
          exact hinj hℓ hℓ' hu
        · rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
      · rw [hempty hR hA]
        omega
    · have := hsmall hR
      omega
  · intro hR hA hB hb
    obtain ⟨e2, he2α, he2β⟩ := hexcl hR hA
    set e1 := -(pE x α β m n r s) 3 / Astar with he1def
    have he1 : Astar * e1 + (pE x α β m n r s) 3 = 0 := by
      rw [he1def]; field_simp; ring
    have hne : e1 ≠ e2 := by
      intro he
      -- Distinctness: a common excluded value forces a vertical line
      -- inside a hyperbola conic.
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < #(BLs θ α β))
      have hyE := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy
      have hy2 : y.1 = e2 := by
        rw [mem_Zs, gv_expand] at hyE
        simp only [← hRdef, ← hAdef, ← hBdef] at hyE
        have hRA : R * y.1 + Bstar = 0 := by rw [hR, hA]; ring
        have h1 : Astar * y.1 + (pE x α β m n r s) 3 = 0 := by
          linear_combination hyE - y.2 * hRA
        have h2 : Astar * e2 + (pE x α β m n r s) 3 = 0 := by
          rw [← he]; exact he1
        have hmul : Astar * (y.1 - e2) = 0 := by
          linear_combination h1 - h2
        have := (mul_eq_zero.mp hmul).resolve_left hB
        linear_combination this
      have hαline : ∀ p : F, gv θ.1 θ.2 α e2 p = 0 := by
        intro p
        have hyα := (mem_BLs.mp hy).1
        rw [gv_expand] at hyα ⊢
        linear_combination hyα + (p - y.2) * he2α -
          (rr θ.1 θ.2 α * y.2 + Ac θ α) * hy2
      have hβline : ∀ p : F, gv θ.1 θ.2 β e2 p = 0 := by
        intro p
        have hyβ := (mem_BLs.mp hy).2
        rw [gv_expand] at hyβ ⊢
        linear_combination hyβ + (p - y.2) * he2β -
          (rr θ.1 θ.2 β * y.2 + Ac θ β) * hy2
      obtain ⟨k, l, hkl, hdtk, hdtl⟩ := exists_two_dt_ne hndt
      obtain ⟨k, hkdt, hkrr⟩ := exists_dt_rr hx hR0 hkl hdtk hdtl
      have hsub : univ.image (fun p : F => (e2, p)) ⊆
          Zs θ.1 θ.2 (tab x α β k) := by
        intro z hz
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
        rw [mem_Zs, gv_tab, hαline p, hβline p]
        ring
      have hcard1 : #(univ.image (fun p : F => (e2, p))) = Fintype.card F := by
        rw [Finset.card_image_of_injective _ (fun p q h => congrArg Prod.snd h),
          Finset.card_univ]
      have hcard2 : #(Zs θ.1 θ.2 (tab x α β k)) = Fintype.card F - 1 :=
        Zs_hyp hkrr hkdt
      have := Finset.card_le_card hsub
      omega
    refine (Finset.card_le_card_of_injOn (t := (univ.erase e1).erase e2)
      (fun ℓ => ℓ.1.1) ?_ ?_).trans ?_
    · intro ℓ hℓ
      obtain ⟨hℓI, hκ, hlam, hv2⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨-, -, hBℓ, hD⟩ := hfact ℓ hℓ
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · intro hu
        have hu : ℓ.1.1 = e2 := hu
        exact hD ⟨by rw [hu]; exact he2α, by rw [hu]; exact he2β⟩
      · intro hu
        have hu : ℓ.1.1 = e1 := hu
        have hne0 : Astar * ℓ.1.1 + (pE x α β m n r s) 3 ≠ 0 := by
          rw [hBℓ]
          exact mul_ne_zero hlam hΔne
        rw [hu] at hne0
        exact hne0 he1
    · intro ℓ hℓ ℓ' hℓ' hu
      exact hinj hℓ hℓ' hu
    · have he2mem : e2 ∈ univ.erase e1 :=
        Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem he2mem,
        Finset.card_erase_of_mem (Finset.mem_univ e1), Finset.card_univ]
      omega

attribute [local instance] Classical.propDecidable in
/-- Type I bound (Lemma 4): empty for small partitions; for large
partitions, injection into `BL × {non-axis conic directions}`. -/
private theorem card_typeI_le (hx : Function.Injective x) (hInd : Ind α β)
    (hR0 : ¬ R0 θ α β)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
    (κf lamf : (F × F) × (F × F) → F)
    (hids : ∀ ℓ ∈ Ev x α β θ m n ∩ Ev x α β θ r s,
      FactIds x α β θ m n r s (κf ℓ) (lamf ℓ) ℓ) :
    (rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 →
      #(typeISet x α β θ m n r s κf) = 0) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 →
      #(typeISet x α β θ m n r s κf) ≤ #(BLs θ α β) *
        (if Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) ≠ 0
          then Fintype.card F - 2
         else if Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) = 0
          then 0 else Fintype.card F - 1)) := by
  classical
  set R := rr θ.1 θ.2 (pE x α β m n r s) with hRdef
  set Astar := Ac θ (pE x α β m n r s) with hAdef
  set Bstar := Bc θ (pE x α β m n r s) with hBdef
  set Δ := pDelta x m n r s with hΔdef
  have hΔne : Δ ≠ 0 := pDelta_ne hx hmn hmr hms hnr hns hrs
  set K : F := if x m + x n = x r + x s then -rr θ.1 θ.2 α else rr θ.1 θ.2 β
    with hKdef
  -- Per-line facts.
  have hfact : ∀ ℓ ∈ typeISet x α β θ m n r s κf,
      ℓ.1.2 ≠ 0 ∧ ℓ.2.2 ≠ 0 ∧ R = 0 ∧ κf ℓ = K * ℓ.1.2 * ℓ.2.2 ∧
        Astar * ℓ.1.2 + Bstar * ℓ.2.2 = (K * Δ) * ℓ.1.2 * ℓ.2.2 ∧
        pt ℓ (-lamf ℓ / κf ℓ) ∈ BLs θ α β := by
    intro ℓ hℓ
    obtain ⟨hℓI, hκ⟩ := Finset.mem_filter.mp hℓ
    have ids := hids ℓ hℓI
    obtain ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩ := ids
    have hv : ℓ.1.2 * ℓ.2.2 ≠ 0 := by
      intro hv
      have ha2' : (gvCoeff θ α ℓ).2.2 = 0 := by
        unfold gvCoeff
        rw [show rr θ.1 θ.2 α * ℓ.1.2 * ℓ.2.2 =
          rr θ.1 θ.2 α * (ℓ.1.2 * ℓ.2.2) by ring, hv]
        ring
      have hb2' : (gvCoeff θ β ℓ).2.2 = 0 := by
        unfold gvCoeff
        rw [show rr θ.1 θ.2 β * ℓ.1.2 * ℓ.2.2 =
          rr θ.1 θ.2 β * (ℓ.1.2 * ℓ.2.2) by ring, hv]
        ring
      rw [ha2'] at ha2
      rw [hb2'] at hb2
      have hDA : pDA x m n r s = 0 :=
        (mul_eq_zero.mp (show κf ℓ * pDA x m n r s = 0 by
          linear_combination ha2)).resolve_left hκ
      have hDB : pDB x m n r s = 0 :=
        (mul_eq_zero.mp hb2.symm).resolve_left hκ
      exact pDA_pDB_ne ⟨hDA, hDB⟩
    have hv1 : ℓ.1.2 ≠ 0 := fun h => hv (by rw [h]; ring)
    have hv2 : ℓ.2.2 ≠ 0 := fun h => hv (by rw [h]; ring)
    have hR : R = 0 := by
      have hmul : R * (ℓ.1.2 * ℓ.2.2) = 0 := by
        have ha2' : rr θ.1 θ.2 α * (ℓ.1.2 * ℓ.2.2) =
            -κf ℓ * pDA x m n r s := by
          have h := ha2
          unfold gvCoeff at h
          linear_combination h
        have hb2' : rr θ.1 θ.2 β * (ℓ.1.2 * ℓ.2.2) =
            κf ℓ * pDB x m n r s := by
          have h := hb2
          unfold gvCoeff at h
          linear_combination h
        rw [hRdef, rr_pE]
        linear_combination pDB x m n r s * ha2' + pDA x m n r s * hb2'
      exact (mul_eq_zero.mp hmul).resolve_right hv
    have hκeq : κf ℓ = K * ℓ.1.2 * ℓ.2.2 := by
      by_cases hcol : x m + x n = x r + x s
      · have hpDA : pDA x m n r s = 1 := by simp [pDA, hcol]
        have ha2' : rr θ.1 θ.2 α * (ℓ.1.2 * ℓ.2.2) = -κf ℓ := by
          have h := ha2
          unfold gvCoeff at h
          rw [hpDA] at h
          linear_combination h
        rw [hKdef, if_pos hcol]
        linear_combination ha2'
      · have hpDB : pDB x m n r s = 1 := by simp [pDB, hcol]
        have hb2' : rr θ.1 θ.2 β * (ℓ.1.2 * ℓ.2.2) = κf ℓ := by
          have h := hb2
          unfold gvCoeff at h
          rw [hpDB] at h
          linear_combination h
        rw [hKdef, if_neg hcol]
        linear_combination -hb2'
    have hconic : Astar * ℓ.1.2 + Bstar * ℓ.2.2 =
        (K * Δ) * ℓ.1.2 * ℓ.2.2 := by
      obtain ⟨-, hc1, -⟩ := gvCoeff_pE_of_factIds ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩
      unfold gvCoeff at hc1
      simp only [← hRdef, ← hAdef, ← hBdef, ← hΔdef] at hc1
      rw [hR] at hc1
      simp only [zero_mul, zero_add] at hc1
      linear_combination hc1 + Δ * hκeq
    have hBL : pt ℓ (-lamf ℓ / κf ℓ) ∈ BLs θ α β := by
      have ht0 : κf ℓ * (-lamf ℓ / κf ℓ) + lamf ℓ = 0 := by
        field_simp; ring
      rw [mem_BLs]
      constructor
      · rw [gv_pt]
        linear_combination ha0 + (-lamf ℓ / κf ℓ) * ha1 +
          (-lamf ℓ / κf ℓ) ^ 2 * ha2 +
          (pCA x m n r s - pDA x m n r s * (-lamf ℓ / κf ℓ)) * ht0
      · rw [gv_pt]
        linear_combination hb0 + (-lamf ℓ / κf ℓ) * hb1 +
          (-lamf ℓ / κf ℓ) ^ 2 * hb2 +
          (pCB x m n r s + pDB x m n r s * (-lamf ℓ / κf ℓ)) * ht0
    exact ⟨hv1, hv2, hR, hκeq, hconic, hBL⟩
  refine ⟨?_, ?_⟩
  · intro hR
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    obtain ⟨-, -, hR', -, -, -⟩ := hfact ℓ hℓ
    exact hR hR'
  · intro hR
    have hK : K ≠ 0 := by
      by_cases hcol : x m + x n = x r + x s
      · have hrrβ : rr θ.1 θ.2 β = 0 := by
          have h := hR
          rw [hRdef, rr_pE] at h
          simp [pDA, pDB, hcol] at h
          exact h
        rw [hKdef, if_pos hcol]
        exact neg_ne_zero.mpr (fun h => hR0 ⟨h, hrrβ⟩)
      · have hrrβ : rr θ.1 θ.2 β ≠ 0 := by
          intro hrrβ
          apply hR0
          constructor
          · have h := hR
            rw [hRdef, rr_pE, hrrβ] at h
            simp [pDB, hcol] at h
            exact h
          · exact hrrβ
        rw [hKdef, if_neg hcol]
        exact hrrβ
    -- Injection into `BL × conic`.
    refine (Finset.card_le_card_of_injOn
      (t := BLs θ α β ×ˢ (univ.filter fun v : F × F =>
        v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ Astar * v.1 + Bstar * v.2 =
          (K * Δ) * v.1 * v.2))
      (fun ℓ => (pt ℓ (-lamf ℓ / κf ℓ), (ℓ.1.2, ℓ.2.2))) ?_ ?_).trans ?_
    · intro ℓ hℓ
      obtain ⟨hv1, hv2, -, -, hconic, hBL⟩ := hfact ℓ hℓ
      exact Finset.mem_product.mpr ⟨hBL, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hv1, hv2, hconic⟩⟩
    · intro ℓ hℓ ℓ' hℓ' heq
      obtain ⟨hℓI, hκ⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨hℓI', hκ'⟩ := Finset.mem_filter.mp hℓ'
      have ids := hids ℓ hℓI
      have ids' := hids ℓ' hℓI'
      obtain ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩ := ids
      obtain ⟨ha0', ha1', ha2', hb0', hb1', hb2'⟩ := ids'
      obtain ⟨-, -, -, hκeq, -, -⟩ := hfact ℓ hℓ
      obtain ⟨-, -, -, hκeq', -, -⟩ := hfact ℓ' hℓ'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hy, hv1eq, hv2eq⟩ := heq
      have hκeq'' : κf ℓ = κf ℓ' := by
        rw [hκeq, hκeq', hv1eq, hv2eq]
      -- Derivative identities recover `t₀`.
      have hDα : ∀ (ℓ : (F × F) × (F × F)) (κ lam : F),
          FactIds x α β θ m n r s κ lam ℓ → κ ≠ 0 →
          (rr θ.1 θ.2 α * (pt ℓ (-lam / κ)).2 + Ac θ α) * ℓ.1.2 +
            (rr θ.1 θ.2 α * (pt ℓ (-lam / κ)).1 + Bc θ α) * ℓ.2.2 =
            κ * (pCA x m n r s - pDA x m n r s * (-lam / κ)) := by
        intro ℓ κ lam hidsℓ hκℓ
        obtain ⟨-, ha1, ha2, -, -, -⟩ := hidsℓ
        have ht0 : κ * (-lam / κ) + lam = 0 := by field_simp; ring
        unfold gvCoeff at ha1 ha2
        simp only [pt]
        linear_combination ha1 + 2 * (-lam / κ) * ha2 -
          pDA x m n r s * ht0
      have hDβ : ∀ (ℓ : (F × F) × (F × F)) (κ lam : F),
          FactIds x α β θ m n r s κ lam ℓ → κ ≠ 0 →
          (rr θ.1 θ.2 β * (pt ℓ (-lam / κ)).2 + Ac θ β) * ℓ.1.2 +
            (rr θ.1 θ.2 β * (pt ℓ (-lam / κ)).1 + Bc θ β) * ℓ.2.2 =
            κ * (pCB x m n r s + pDB x m n r s * (-lam / κ)) := by
        intro ℓ κ lam hidsℓ hκℓ
        obtain ⟨-, -, -, -, hb1, hb2⟩ := hidsℓ
        have ht0 : κ * (-lam / κ) + lam = 0 := by field_simp; ring
        unfold gvCoeff at hb1 hb2
        simp only [pt]
        linear_combination hb1 + 2 * (-lam / κ) * hb2 +
          pDB x m n r s * ht0
      have ht0eq : -lamf ℓ / κf ℓ = -lamf ℓ' / κf ℓ' := by
        by_cases hcol : x m + x n = x r + x s
        · have hpDA : pDA x m n r s = 1 := by simp [pDA, hcol]
          have h1 := hDα ℓ (κf ℓ) (lamf ℓ) ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩ hκ
          have h2 := hDα ℓ' (κf ℓ') (lamf ℓ') ⟨ha0', ha1', ha2', hb0', hb1', hb2'⟩ hκ'
          rw [hpDA] at h1
          rw [← hy, ← hv1eq, ← hv2eq, hpDA] at h2
          have hmul : κf ℓ * ((-lamf ℓ / κf ℓ) - (-lamf ℓ' / κf ℓ')) = 0 := by
            linear_combination h1 - h2 + (pCA x m n r s - (-lamf ℓ' / κf ℓ')) * hκeq''
          have := (mul_eq_zero.mp hmul).resolve_left hκ
          linear_combination this
        · have hpDB : pDB x m n r s = 1 := by simp [pDB, hcol]
          have h1 := hDβ ℓ (κf ℓ) (lamf ℓ) ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩ hκ
          have h2 := hDβ ℓ' (κf ℓ') (lamf ℓ') ⟨ha0', ha1', ha2', hb0', hb1', hb2'⟩ hκ'
          rw [hpDB] at h1
          rw [← hy, ← hv1eq, ← hv2eq, hpDB] at h2
          have hmul : κf ℓ * ((-lamf ℓ / κf ℓ) - (-lamf ℓ' / κf ℓ')) = 0 := by
            linear_combination h2 - h1 - (pCB x m n r s + (-lamf ℓ' / κf ℓ')) * hκeq''
          have := (mul_eq_zero.mp hmul).resolve_left hκ
          linear_combination this
      have hu1eq : ℓ.1.1 = ℓ'.1.1 := by
        have h := congrArg Prod.fst hy
        simp only [pt] at h
        rw [ht0eq, hv1eq] at h
        linear_combination h
      have hu2eq : ℓ.2.1 = ℓ'.2.1 := by
        have h := congrArg Prod.snd hy
        simp only [pt] at h
        rw [ht0eq, hv2eq] at h
        linear_combination h
      exact Prod.ext (Prod.ext hu1eq hv1eq) (Prod.ext hu2eq hv2eq)
    · rw [Finset.card_product]
      refine Nat.mul_le_mul_left _ ?_
      have hC : K * Δ ≠ 0 := mul_ne_zero hK hΔne
      have h := conic_count (A := Astar) (B := Bstar) (C := K * Δ) hC
      exact h

/-- Compensation (Class C Lemma 4): dt-all, large partition, exactly one
of `A*, B*` zero implies `|BL| ≤ 1`. -/
private theorem card_BLs_le_one_of_exactly_one (hx : Function.Injective x)
    (hInd : Ind α β) (hR0 : ¬ R0 θ α β)
    (hdtall : ∀ k : Fin 4, dt (tab x α β k) ≠ 0)
    {m n r s : Fin 4}
    (hR : rr θ.1 θ.2 (pE x α β m n r s) = 0)
    (hone : (Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
      (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) :
    #(BLs θ α β) ≤ 1 := by
  by_contra hb
  push Not at hb
  obtain ⟨y1, hy1, y2, hy2, hyne⟩ := Finset.one_lt_card.mp hb
  obtain ⟨k, hkdt, hkrr⟩ := exists_dt_rr hx hR0 (by decide : (0 : Fin 4) ≠ 1)
    (hdtall 0) (hdtall 1)
  have hcard2 : #(Zs θ.1 θ.2 (tab x α β k)) = Fintype.card F - 1 :=
    Zs_hyp hkrr hkdt
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  rcases hone with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · -- `BL` lies on a horizontal line; every table conic contains it.
    have hyE1 := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy1
    have hyE2 := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy2
    rw [mem_Zs, gv_expand, hR, hA] at hyE1 hyE2
    simp only [zero_mul, add_zero, zero_add] at hyE1 hyE2
    have hyeq : y2.2 = y1.2 := by
      have hmul : Bc θ (pE x α β m n r s) * (y2.2 - y1.2) = 0 := by
        linear_combination hyE2 - hyE1
      have := (mul_eq_zero.mp hmul).resolve_left hB
      linear_combination this
    have hy1ne : y1.1 ≠ y2.1 := by
      intro h
      exact hyne (Prod.ext h hyeq.symm)
    have hline : ∀ (E : Fin 4 → F), gv θ.1 θ.2 E y1.1 y1.2 = 0 →
        gv θ.1 θ.2 E y2.1 y2.2 = 0 → ∀ p : F, gv θ.1 θ.2 E p y1.2 = 0 := by
      intro E hE1 hE2 p
      rw [gv_expand] at hE1 hE2 ⊢
      have hD : rr θ.1 θ.2 E * y1.2 + Ac θ E = 0 := by
        have hmul : (y1.1 - y2.1) * (rr θ.1 θ.2 E * y1.2 + Ac θ E) = 0 := by
          linear_combination hE1 - hE2 + (rr θ.1 θ.2 E * y2.1 + Bc θ E) * hyeq
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hy1ne)
      linear_combination hE1 + (p - y1.1) * hD
    have hsub : univ.image (fun p : F => (p, y1.2)) ⊆
        Zs θ.1 θ.2 (tab x α β k) := by
      intro z hz
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
      rw [mem_Zs, gv_tab,
        hline α (mem_BLs.mp hy1).1 (mem_BLs.mp hy2).1 p,
        hline β (mem_BLs.mp hy1).2 (mem_BLs.mp hy2).2 p]
      ring
    have hcard1 : #(univ.image (fun p : F => (p, y1.2))) = Fintype.card F := by
      rw [Finset.card_image_of_injective _ (fun p q h => congrArg Prod.fst h),
        Finset.card_univ]
    have := Finset.card_le_card hsub
    omega
  · -- `BL` lies on a vertical line.
    have hyE1 := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy1
    have hyE2 := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy2
    rw [mem_Zs, gv_expand, hR, hB] at hyE1 hyE2
    simp only [zero_mul, add_zero, zero_add] at hyE1 hyE2
    have hyeq : y2.1 = y1.1 := by
      have hmul : Ac θ (pE x α β m n r s) * (y2.1 - y1.1) = 0 := by
        linear_combination hyE2 - hyE1
      have := (mul_eq_zero.mp hmul).resolve_left hA
      linear_combination this
    have hy2ne : y1.2 ≠ y2.2 := by
      intro h
      exact hyne (Prod.ext hyeq.symm h)
    have hline : ∀ (E : Fin 4 → F), gv θ.1 θ.2 E y1.1 y1.2 = 0 →
        gv θ.1 θ.2 E y2.1 y2.2 = 0 → ∀ p : F, gv θ.1 θ.2 E y1.1 p = 0 := by
      intro E hE1 hE2 p
      rw [gv_expand] at hE1 hE2 ⊢
      have hD : rr θ.1 θ.2 E * y1.1 + Bc θ E = 0 := by
        have hmul : (y1.2 - y2.2) * (rr θ.1 θ.2 E * y1.1 + Bc θ E) = 0 := by
          linear_combination hE1 - hE2 + (rr θ.1 θ.2 E * y2.2 + Ac θ E) * hyeq
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hy2ne)
      linear_combination hE1 + (p - y1.2) * hD
    have hsub : univ.image (fun p : F => (y1.1, p)) ⊆
        Zs θ.1 θ.2 (tab x α β k) := by
      intro z hz
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
      rw [mem_Zs, gv_tab,
        hline α (mem_BLs.mp hy1).1 (mem_BLs.mp hy2).1 p,
        hline β (mem_BLs.mp hy1).2 (mem_BLs.mp hy2).2 p]
      ring
    have hcard1 : #(univ.image (fun p : F => (y1.1, p))) = Fintype.card F := by
      rw [Finset.card_image_of_injective _ (fun p q h => congrArg Prod.snd h),
        Finset.card_univ]
    have := Finset.card_le_card hsub
    omega

attribute [local instance] Classical.propDecidable in
/-- Partition intersection bounds (Lemma 4, assembled cases). -/
private theorem part_inter_cases (hx : Function.Injective x) (hInd : Ind α β)
    (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s) :
    (rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 →
      #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤ #(BLs θ α β) + 2) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Ac θ (pE x α β m n r s) ≠ 0 →
      Bc θ (pE x α β m n r s) ≠ 0 →
      #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤
        #(BLs θ α β) * (Fintype.card F - 1)) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 →
      ((Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
       (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) →
      #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤
          #(BLs θ α β) * (Fintype.card F - 1) + (Fintype.card F - 1) +
            #(BLs θ α β) ∧
        (1 ≤ #(BLs θ α β) →
          #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤
            #(BLs θ α β) * (Fintype.card F - 1) + (Fintype.card F - 2) +
              #(BLs θ α β))) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Ac θ (pE x α β m n r s) = 0 →
      Bc θ (pE x α β m n r s) = 0 →
      #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤ 2 * Fintype.card F - 2) := by
  classical
  set Iset := Ev x α β θ m n ∩ Ev x α β θ r s with hIdef
  obtain ⟨k, -, -, hkdt, -⟩ := exists_two_dt_ne hndt
  have hb2 : #(BLs θ α β) ≤ 2 := card_BLs_le hx hInd hkdt
  have hex : ∀ ℓ : (F × F) × (F × F), ∃ κ lam : F,
      ℓ ∈ Iset → FactIds x α β θ m n r s κ lam ℓ := by
    intro ℓ
    by_cases hℓ : ℓ ∈ Iset
    · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hℓ
      obtain ⟨κ, lam, hids⟩ := factorisation hx hmn hmr hms hnr hns hrs h1 h2
      exact ⟨κ, lam, fun _ => hids⟩
    · exact ⟨0, 0, fun h => absurd h hℓ⟩
  choose κf lamf hids using hex
  have hids' : ∀ ℓ ∈ Iset, FactIds x α β θ m n r s (κf ℓ) (lamf ℓ) ℓ :=
    fun ℓ hℓ => hids ℓ hℓ
  have hcover : Iset ⊆ constLines (BLs θ α β) ∪ typeISet x α β θ m n r s κf ∪
      typeHSet x α β θ m n r s κf lamf ∪ typeVSet x α β θ m n r s κf lamf := by
    intro ℓ hℓ
    have ids := hids' ℓ hℓ
    obtain ⟨ha0, ha1, ha2, hb0, hb1, hb2'⟩ := ids
    by_cases hκ : κf ℓ ≠ 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hℓ, hκ⟩)))
    · push Not at hκ
      by_cases hlam : lamf ℓ = 0
      · -- Type 0: constant base line.
        simp only [hκ, hlam, zero_mul, sub_zero, add_zero, neg_zero] at ha0 ha1 ha2 hb0 hb1 hb2'
        have hBLpt : ∀ t : F, pt ℓ t ∈ BLs θ α β := by
          intro t
          rw [mem_BLs]
          constructor <;> rw [gv_pt] <;> simp [ha0, ha1, ha2, hb0, hb1, hb2']
        by_cases hconst : ℓ.1.2 = 0 ∧ ℓ.2.2 = 0
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ ?_))
          refine Finset.mem_image.mpr ⟨pt ℓ (x 0), hBLpt (x 0), ?_⟩
          obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
          have hb1'' : b1 = 0 := hconst.1
          have hb2'' : b2 = 0 := hconst.2
          simp only [pt, hb1'', hb2'', zero_mul, add_zero]
        · exfalso
          have hsub : ({pt ℓ (x 0), pt ℓ (x 1), pt ℓ (x 2)} :
              Finset (F × F)) ⊆ BLs θ α β := by
            intro P hP
            simp only [Finset.mem_insert, Finset.mem_singleton] at hP
            rcases hP with rfl | rfl | rfl
            · exact hBLpt _
            · exact hBLpt _
            · exact hBLpt _
          have d1 : pt ℓ (x 0) ≠ pt ℓ (x 1) :=
            pt_inj_of_nonconst (hx.ne (by decide)) hconst
          have d2 : pt ℓ (x 0) ≠ pt ℓ (x 2) :=
            pt_inj_of_nonconst (hx.ne (by decide)) hconst
          have d3 : pt ℓ (x 1) ≠ pt ℓ (x 2) :=
            pt_inj_of_nonconst (hx.ne (by decide)) hconst
          have hcard : #({pt ℓ (x 0), pt ℓ (x 1), pt ℓ (x 2)} :
              Finset (F × F)) = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [d1, d2]),
              Finset.card_insert_of_notMem (by simp [d3]), Finset.card_singleton]
          have := Finset.card_le_card hsub
          omega
      · -- Type II: axis direction.
        have haxis : ℓ.1.2 = 0 ∨ ℓ.2.2 = 0 := by
          by_contra haxis
          push Not at haxis
          rw [hκ] at ha2 hb2'
          simp only [zero_mul, neg_zero] at ha2 hb2'
          have hrrα : rr θ.1 θ.2 α = 0 := by
            have h := ha2
            unfold gvCoeff at h
            have hmul : rr θ.1 θ.2 α * (ℓ.1.2 * ℓ.2.2) = 0 := by
              linear_combination h
            exact (mul_eq_zero.mp hmul).resolve_right
              (mul_ne_zero haxis.1 haxis.2)
          have hrrβ : rr θ.1 θ.2 β = 0 := by
            have h := hb2'
            unfold gvCoeff at h
            have hmul : rr θ.1 θ.2 β * (ℓ.1.2 * ℓ.2.2) = 0 := by
              linear_combination h
            exact (mul_eq_zero.mp hmul).resolve_right
              (mul_ne_zero haxis.1 haxis.2)
          exact hR0 ⟨hrrα, hrrβ⟩
        rcases haxis with hv1 | hv2
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hℓ, hκ, hlam, hv1⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hℓ, hκ, hlam, hv2⟩))
  have hIcard : #Iset ≤ #(constLines (BLs θ α β)) +
      #(typeISet x α β θ m n r s κf) + #(typeHSet x α β θ m n r s κf lamf) +
      #(typeVSet x α β θ m n r s κf lamf) := by
    refine (Finset.card_le_card hcover).trans ?_
    have h1 := Finset.card_union_le (constLines (BLs θ α β) ∪
      typeISet x α β θ m n r s κf ∪ typeHSet x α β θ m n r s κf lamf)
      (typeVSet x α β θ m n r s κf lamf)
    have h2 := Finset.card_union_le (constLines (BLs θ α β) ∪
      typeISet x α β θ m n r s κf) (typeHSet x α β θ m n r s κf lamf)
    have h3 := Finset.card_union_le (constLines (BLs θ α β))
      (typeISet x α β θ m n r s κf)
    omega
  rw [card_constLines] at hIcard
  obtain ⟨hTI_small, hTI_large⟩ :=
    card_typeI_le hx hInd hR0 hmn hmr hms hnr hns hrs κf lamf hids'
  obtain ⟨hTH, hTH_small, hTH_empty, hTH_imp⟩ :=
    card_typeH_le hx hInd hR0 hndt hq hmn hmr hms hnr hns hrs κf lamf hids'
  obtain ⟨hTV, hTV_small, hTV_empty, hTV_imp⟩ :=
    card_typeV_le hx hInd hR0 hndt hq hmn hmr hms hnr hns hrs κf lamf hids'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hR
    rw [hTI_small hR] at hIcard
    have h1 := hTH_small hR
    have h2 := hTV_small hR
    omega
  · intro hR hA hB
    have hTI := hTI_large hR
    rw [if_pos ⟨hA, hB⟩] at hTI
    rw [hTH_empty hR hA, hTV_empty hR hB] at hIcard
    have hmul : #(BLs θ α β) * (Fintype.card F - 2) + #(BLs θ α β) =
        #(BLs θ α β) * (Fintype.card F - 1) := by
      calc #(BLs θ α β) * (Fintype.card F - 2) + #(BLs θ α β)
          = #(BLs θ α β) * ((Fintype.card F - 2) + 1) := by ring
        _ = #(BLs θ α β) * (Fintype.card F - 1) := by congr 1; omega
    omega
  · intro hR hone
    have hTI := hTI_large hR
    rcases hone with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [if_neg (fun h => h.1 hA), if_neg (fun h => hB h.2)] at hTI
      rw [hTV_empty hR hB] at hIcard
      constructor
      · omega
      · intro hb
        have hTH' := hTH_imp hR hA hB hb
        omega
    · rw [if_neg (fun h => h.2 hB), if_neg (fun h => hA h.1)] at hTI
      rw [hTH_empty hR hA] at hIcard
      constructor
      · omega
      · intro hb
        have hTV' := hTV_imp hR hB hA hb
        omega
  · intro hR hA hB
    have hb0 : #(BLs θ α β) = 0 := by
      rw [BLs_eq_empty_of_pE hInd hR hA hB]
      simp
    have hTI := hTI_large hR
    rw [if_neg (fun h => h.1 hA), if_pos ⟨hA, hB⟩] at hTI
    omega

/-- `Δ_π` factorisations (both pairs). -/
private theorem pDelta_eq_factor (hx : Function.Injective x)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
    (hcol : x m + x n ≠ x r + x s) :
    pDelta x m n r s = (pDeltaPar x m n r s + x m) * (pDeltaPar x m n r s + x n) ∧
    pDelta x m n r s = (pDeltaPar x m n r s + x r) * (pDeltaPar x m n r s + x s) := by
  set δ := pDeltaPar x m n r s with hδdef
  have hδ : ((x m + x n) - (x r + x s)) * δ = x r * x s - x m * x n := by
    rw [hδdef, pDeltaPar]
    field_simp
  have hS : (x m + x n) + (x r + x s) = x 0 + x 1 + x 2 + x 3 := by
    have hsum := sum_x_of_distinct (x := x) hmn hmr hms hnr hns hrs
    linear_combination hsum
  constructor
  · simp only [pDelta, pDA, pDB, pCA, pCB, if_neg hcol, ← hδdef]
    linear_combination -δ * hS
  · simp only [pDelta, pDA, pDB, pCA, pCB, if_neg hcol, ← hδdef]
    linear_combination -δ * hS + hδ

/-- Every index is one of four distinct indices. -/
private theorem eq_of_distinct {m n r s k : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r)
    (hms : m ≠ s) (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s) :
    k = m ∨ k = n ∨ k = r ∨ k = s := by
  have hcard : #({m, n, r, s} : Finset (Fin 4)) = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hmn, hmr, hms]),
      Finset.card_insert_of_notMem (by simp [hnr, hns]), Finset.card_pair hrs]
  have huniv : ({m, n, r, s} : Finset (Fin 4)) = univ :=
    Finset.eq_univ_of_card _ (by rw [hcard]; simp)
  have hk : k ∈ ({m, n, r, s} : Finset (Fin 4)) := by
    rw [huniv]; exact Finset.mem_univ k
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  exact hk

/-- Lemma 5(b): if some table has `rr = 0` (off R0), no partition is large. -/
private theorem no_large_of_rr_tab_zero (hx : Function.Injective x)
    (hR0 : ¬ R0 θ α β) {k : Fin 4} (hk : rr θ.1 θ.2 (tab x α β k) = 0)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s) :
    rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 := by
  intro hlarge
  rw [rr_tab] at hk
  by_cases hcol : x m + x n = x r + x s
  · have hrrβ : rr θ.1 θ.2 β = 0 := by
      rw [rr_pE] at hlarge
      simp [pDA, pDB, hcol] at hlarge
      exact hlarge
    apply hR0
    constructor
    · rw [hrrβ] at hk
      simpa using hk
    · exact hrrβ
  · have hrrβ : rr θ.1 θ.2 β ≠ 0 := by
      intro hrrβ
      apply hR0
      constructor
      · rw [hrrβ] at hk
        simpa using hk
      · exact hrrβ
    have hδk : pDeltaPar x m n r s + x k = 0 := by
      have h1 : rr θ.1 θ.2 α + (x 0 + x 1 + x 2 + x 3 +
          pDeltaPar x m n r s) * rr θ.1 θ.2 β = 0 := by
        rw [rr_pE] at hlarge
        simp only [pDA, pDB, if_neg hcol] at hlarge
        linear_combination hlarge
      have hmul : (pDeltaPar x m n r s + x k) * rr θ.1 θ.2 β = 0 := by
        linear_combination h1 - hk
      exact (mul_eq_zero.mp hmul).resolve_right hrrβ
    obtain ⟨hfact1, hfact2⟩ := pDelta_eq_factor hx hmn hmr hms hnr hns hrs hcol
    have hΔne := pDelta_ne hx hmn hmr hms hnr hns hrs
    rcases eq_of_distinct hmn hmr hms hnr hns hrs (k := k) with rfl | rfl | rfl | rfl
    · rw [hfact1, hδk] at hΔne
      simp at hΔne
    · rw [hfact1, hδk] at hΔne
      simp at hΔne
    · rw [hfact2, hδk] at hΔne
      simp at hΔne
    · rw [hfact2, hδk] at hΔne
      simp at hΔne

/-- Large non-collision partition criterion. -/
private theorem large_iff_of_noncoll {m n r s : Fin 4}
    (hcol : x m + x n ≠ x r + x s) :
    rr θ.1 θ.2 (pE x α β m n r s) = 0 ↔
      rr θ.1 θ.2 α + (x 0 + x 1 + x 2 + x 3 + pDeltaPar x m n r s) *
        rr θ.1 θ.2 β = 0 := by
  rw [rr_pE]
  simp only [pDA, pDB, if_neg hcol, one_mul, add_comm (rr θ.1 θ.2 α)]

/-- Large collision partition criterion. -/
private theorem large_iff_of_coll {m n r s : Fin 4}
    (hcol : x m + x n = x r + x s) :
    rr θ.1 θ.2 (pE x α β m n r s) = 0 ↔ rr θ.1 θ.2 β = 0 := by
  rw [rr_pE]
  simp [pDA, pDB, hcol]

/-- Two large non-collision partitions with distinct `δ` are impossible. -/
private theorem not_large_of_delta_ne (hR0 : ¬ R0 θ α β)
    {m n r s m' n' r' s' : Fin 4}
    (hcol : x m + x n ≠ x r + x s) (hcol' : x m' + x n' ≠ x r' + x s')
    (hδ : pDeltaPar x m n r s ≠ pDeltaPar x m' n' r' s') :
    ¬ (rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
      rr θ.1 θ.2 (pE x α β m' n' r' s') = 0) := by
  rintro ⟨h1, h2⟩
  rw [large_iff_of_noncoll hcol] at h1
  rw [large_iff_of_noncoll hcol'] at h2
  have hrrβ : rr θ.1 θ.2 β ≠ 0 := by
    intro hrrβ
    apply hR0
    constructor
    · rw [hrrβ] at h1
      simpa using h1
    · exact hrrβ
  have hmul : (pDeltaPar x m n r s - pDeltaPar x m' n' r' s') *
      rr θ.1 θ.2 β = 0 := by
    linear_combination h1 - h2
  exact hδ (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hrrβ))

/-- `δ₀ = δ₁` iff the third partition collides. -/
private theorem delta01_eq_iff (hx : Function.Injective x)
    (h0 : x 0 + x 1 ≠ x 2 + x 3) (h1 : x 0 + x 2 ≠ x 1 + x 3) :
    pDeltaPar x 0 1 2 3 = pDeltaPar x 0 2 1 3 ↔ x 0 + x 3 = x 1 + x 2 := by
  have hdiff : pDeltaPar x 0 1 2 3 - pDeltaPar x 0 2 1 3 =
      (-(x 0 - x 3) * (x 1 - x 2) * (x 0 - x 1 - x 2 + x 3)) /
        (((x 0 + x 1) - (x 2 + x 3)) * ((x 0 + x 2) - (x 1 + x 3))) := by
    unfold pDeltaPar
    field_simp
    ring
  constructor
  · intro heq
    have hnum : -(x 0 - x 3) * (x 1 - x 2) * (x 0 - x 1 - x 2 + x 3) = 0 := by
      have h0' : pDeltaPar x 0 1 2 3 - pDeltaPar x 0 2 1 3 = 0 := by
        rw [heq]; ring
      rw [hdiff] at h0'
      exact (div_eq_zero_iff.mp h0').resolve_right
        (mul_ne_zero (sub_ne_zero.mpr h0) (sub_ne_zero.mpr h1))
    have h3 : x 0 - x 1 - x 2 + x 3 = 0 := by
      have h := (mul_eq_zero.mp hnum).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hx.ne (by decide))))
          (sub_ne_zero.mpr (hx.ne (by decide))))
      exact h
    linear_combination h3
  · intro hcol
    have h3 : x 0 - x 1 - x 2 + x 3 = 0 := by linear_combination hcol
    have h0' : pDeltaPar x 0 1 2 3 - pDeltaPar x 0 2 1 3 = 0 := by
      rw [hdiff, h3]
      simp
    linear_combination h0'

/-- `δ₀ = δ₂` iff the second partition collides. -/
private theorem delta02_eq_iff (hx : Function.Injective x)
    (h0 : x 0 + x 1 ≠ x 2 + x 3) (h2 : x 0 + x 3 ≠ x 1 + x 2) :
    pDeltaPar x 0 1 2 3 = pDeltaPar x 0 3 1 2 ↔ x 0 + x 2 = x 1 + x 3 := by
  have hdiff : pDeltaPar x 0 1 2 3 - pDeltaPar x 0 3 1 2 =
      (-(x 0 - x 2) * (x 1 - x 3) * (x 0 - x 1 + x 2 - x 3)) /
        (((x 0 + x 1) - (x 2 + x 3)) * ((x 0 + x 3) - (x 1 + x 2))) := by
    unfold pDeltaPar
    field_simp
    ring
  constructor
  · intro heq
    have hnum : -(x 0 - x 2) * (x 1 - x 3) * (x 0 - x 1 + x 2 - x 3) = 0 := by
      have h0' : pDeltaPar x 0 1 2 3 - pDeltaPar x 0 3 1 2 = 0 := by
        rw [heq]; ring
      rw [hdiff] at h0'
      exact (div_eq_zero_iff.mp h0').resolve_right
        (mul_ne_zero (sub_ne_zero.mpr h0) (sub_ne_zero.mpr h2))
    have h3 : x 0 - x 1 + x 2 - x 3 = 0 :=
      (mul_eq_zero.mp hnum).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hx.ne (by decide))))
          (sub_ne_zero.mpr (hx.ne (by decide))))
    linear_combination h3
  · intro hcol
    have h3 : x 0 - x 1 + x 2 - x 3 = 0 := by linear_combination hcol
    have h0' : pDeltaPar x 0 1 2 3 - pDeltaPar x 0 3 1 2 = 0 := by
      rw [hdiff, h3]
      simp
    linear_combination h0'

/-- `δ₁ = δ₂` iff the first partition collides. -/
private theorem delta12_eq_iff (hx : Function.Injective x)
    (h1 : x 0 + x 2 ≠ x 1 + x 3) (h2 : x 0 + x 3 ≠ x 1 + x 2) :
    pDeltaPar x 0 2 1 3 = pDeltaPar x 0 3 1 2 ↔ x 0 + x 1 = x 2 + x 3 := by
  have hdiff : pDeltaPar x 0 2 1 3 - pDeltaPar x 0 3 1 2 =
      (-(x 0 - x 1) * (x 2 - x 3) * (x 0 + x 1 - x 2 - x 3)) /
        (((x 0 + x 2) - (x 1 + x 3)) * ((x 0 + x 3) - (x 1 + x 2))) := by
    unfold pDeltaPar
    field_simp
    ring
  constructor
  · intro heq
    have hnum : -(x 0 - x 1) * (x 2 - x 3) * (x 0 + x 1 - x 2 - x 3) = 0 := by
      have h0' : pDeltaPar x 0 2 1 3 - pDeltaPar x 0 3 1 2 = 0 := by
        rw [heq]; ring
      rw [hdiff] at h0'
      exact (div_eq_zero_iff.mp h0').resolve_right
        (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2))
    have h3 : x 0 + x 1 - x 2 - x 3 = 0 :=
      (mul_eq_zero.mp hnum).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hx.ne (by decide))))
          (sub_ne_zero.mpr (hx.ne (by decide))))
    linear_combination h3
  · intro hcol
    have h3 : x 0 + x 1 - x 2 - x 3 = 0 := by linear_combination hcol
    have h0' : pDeltaPar x 0 2 1 3 - pDeltaPar x 0 3 1 2 = 0 := by
      rw [hdiff, h3]
      simp
    linear_combination h0'

/-- Two collisions force the third (then `2 = 0` in `F`). -/
private theorem coll_of_coll_coll (hx : Function.Injective x)
    (h0 : x 0 + x 1 = x 2 + x 3) (h1 : x 0 + x 2 = x 1 + x 3) :
    x 0 + x 3 = x 1 + x 2 := by
  have h2 : (2 : F) = 0 := by
    have hmul : (2 : F) * (x 1 - x 2) = 0 := by
      linear_combination h0 - h1
    exact (mul_eq_zero.mp hmul).resolve_right
      (sub_ne_zero.mpr (hx.ne (by decide)))
  linear_combination h0 + (x 3 - x 1) * h2

/-- Number of tables with `rr = 0` at `θ`. -/
private def nrr0 (x α β : Fin 4 → F) (θ : F × F) : ℕ :=
  #(univ.filter fun k : Fin 4 => rr θ.1 θ.2 (tab x α β k) = 0)

/-- Number of cross tables (`dt = 0`, `rr ≠ 0`) at `θ`. -/
private def ncross (x α β : Fin 4 → F) (θ : F × F) : ℕ :=
  #(univ.filter fun k : Fin 4 =>
    dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0)

private theorem sum_pairs4 (f : Fin 4 × Fin 4 → ℤ) :
    ∑ p ∈ pairs4, f p = f (0, 1) + f (0, 2) + f (0, 3) + f (1, 2) +
      f (1, 3) + f (2, 3) := by
  rw [show pairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Event-sum lower bound in terms of cross/`rr = 0` table counts. -/
private theorem sum_Ev_lb (hx : Function.Injective x) (hInd : Ind α β)
    (hq : 4 ≤ Fintype.card F) (hEmp : ∀ k : Fin 4, ¬ Emp θ.1 θ.2 (tab x α β k)) :
    (∑ p ∈ pairs4, (#(Ev x α β θ p.1 p.2) : ℤ)) ≥
      6 * ((Fintype.card F : ℤ) - 1) ^ 2 +
        3 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) * ncross x α β θ +
          nrr0 x α β θ) := by
  classical
  set q : ℤ := (Fintype.card F : ℤ) with hqdef
  have hq' : (4 : ℤ) ≤ q := by rw [hqdef]; exact_mod_cast hq
  -- Table size lower bounds `z_k ≥ (q-1) + δ_k`.
  have hz : ∀ k : Fin 4, (#(Zs θ.1 θ.2 (tab x α β k)) : ℤ) ≥
      (q - 1) + (if dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0
        then q else if rr θ.1 θ.2 (tab x α β k) = 0 then 1 else 0) := by
    intro k
    have h := Zs_tab_lb (x := x) (θ := θ) hInd k
    rw [if_neg (hEmp k)] at h
    by_cases hcross : dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0
    · rw [if_pos hcross] at h
      rw [if_pos hcross]
      have h' : (2 * Fintype.card F - 1 : ℕ) ≤ #(Zs θ.1 θ.2 (tab x α β k)) := h
      have : ((2 * Fintype.card F - 1 : ℕ) : ℤ) ≤
          #(Zs θ.1 θ.2 (tab x α β k)) := by exact_mod_cast h'
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * Fintype.card F)] at this
      push_cast at this
      linarith
    · rw [if_neg hcross] at h
      by_cases hrr : rr θ.1 θ.2 (tab x α β k) = 0
      · rw [if_pos hrr] at h
        rw [if_neg hcross, if_pos hrr]
        have : (Fintype.card F : ℤ) ≤ #(Zs θ.1 θ.2 (tab x α β k)) := by
          exact_mod_cast h
        linarith
      · rw [if_neg hrr] at h
        rw [if_neg hcross, if_neg hrr]
        have : ((Fintype.card F - 1 : ℕ) : ℤ) ≤
            #(Zs θ.1 θ.2 (tab x α β k)) := by exact_mod_cast h
        rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F)] at this
        push_cast at this
        linarith
  have hδnn : ∀ k : Fin 4, (0 : ℤ) ≤
      (if dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0
        then q else if rr θ.1 θ.2 (tab x α β k) = 0 then 1 else 0) := by
    intro k
    split_ifs <;> omega
  have hpair : ∀ m n : Fin 4, m ≠ n →
      (#(Ev x α β θ m n) : ℤ) ≥ (q - 1) ^ 2 + (q - 1) *
        ((if dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0
          then q else if rr θ.1 θ.2 (tab x α β m) = 0 then 1 else 0) +
         (if dt (tab x α β n) = 0 ∧ rr θ.1 θ.2 (tab x α β n) ≠ 0
          then q else if rr θ.1 θ.2 (tab x α β n) = 0 then 1 else 0)) := by
    intro m n hmn
    rw [card_Ev hx hmn]
    push_cast
    have hm := hz m
    have hn := hz n
    have hδm := hδnn m
    have hδn := hδnn n
    nlinarith [mul_nonneg hδm hδn, mul_le_mul hm hn (by linarith : (0 : ℤ) ≤
        q - 1 + (if dt (tab x α β n) = 0 ∧ rr θ.1 θ.2 (tab x α β n) ≠ 0
          then q else if rr θ.1 θ.2 (tab x α β n) = 0 then 1 else 0))
      (by positivity : (0 : ℤ) ≤ #(Zs θ.1 θ.2 (tab x α β m)))]
  have hδsum : ∑ k : Fin 4,
      (if dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0
        then q else if rr θ.1 θ.2 (tab x α β k) = 0 then 1 else 0) =
      q * ncross x α β θ + nrr0 x α β θ := by
    have hsplit : ∀ k : Fin 4,
        (if dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0
          then q else if rr θ.1 θ.2 (tab x α β k) = 0 then 1 else 0) =
        (if dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0
          then q else 0) +
        (if rr θ.1 θ.2 (tab x α β k) = 0 then 1 else 0) := by
      intro k
      by_cases hcross : dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0
      · rw [if_pos hcross, if_pos hcross, if_neg hcross.2]
        ring
      · rw [if_neg hcross, if_neg hcross]
        ring
    rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter]
      simp [ncross, Finset.sum_const, nsmul_eq_mul]
      ring
    · rw [← Finset.sum_filter]
      simp [nrr0]
  rw [sum_pairs4]
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h03 := hpair 0 3 (by decide)
  have h12 := hpair 1 2 (by decide)
  have h13 := hpair 1 3 (by decide)
  have h23 := hpair 2 3 (by decide)
  rw [Fin.sum_univ_four] at hδsum
  push_cast
  push_cast at hδsum
  nlinarith [h01, h02, h03, h12, h13, h23, hδsum]

/-- Star count bound in terms of cross/`rr = 0` table counts. -/
private theorem starSet_card_le' (hx : Function.Injective x) (hInd : Ind α β)
    (hBL : #(BLs θ α β) ≤ 2) (hq : 4 ≤ Fintype.card F)
    (hEmp : ∀ k : Fin 4, ¬ Emp θ.1 θ.2 (tab x α β k)) :
    (#(starSet x α β θ) : ℤ) ≤
      (2 * ncross x α β θ + nrr0 x α β θ) * #(BLs θ α β) *
        ((Fintype.card F : ℤ) - 1) := by
  classical
  have hcentre : ∀ m : Fin 4, (#(centre x α β θ m) : ℤ) ≤
      (if dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0 then 2
       else if rr θ.1 θ.2 (tab x α β m) = 0 then 1 else 0) *
        #(BLs θ α β) * ((Fintype.card F : ℤ) - 1) := by
    intro m
    have h := card_centre_le (θ := θ) hx hInd m
    by_cases hcross : dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0
    · rw [if_pos hcross] at h
      rw [if_pos hcross]
      have h' : (#(centre x α β θ m) : ℤ) ≤
          2 * (#(BLs θ α β) : ℤ) * ((Fintype.card F : ℤ) - 1) := by
        have h1 : 1 ≤ Fintype.card F := by omega
        zify [h1] at h
        exact_mod_cast h
      linarith
    · rw [if_neg hcross] at h
      by_cases hrr : rr θ.1 θ.2 (tab x α β m) = 0
      · rw [if_pos ⟨hrr, hEmp m⟩] at h
        rw [if_neg hcross, if_pos hrr]
        have h' : (#(centre x α β θ m) : ℤ) ≤
            1 * (#(BLs θ α β) : ℤ) * ((Fintype.card F : ℤ) - 1) := by
          have h1 : 1 ≤ Fintype.card F := by omega
          zify [h1] at h
          exact_mod_cast h
        linarith
      · have hline : ¬ (rr θ.1 θ.2 (tab x α β m) = 0 ∧
            ¬ Emp θ.1 θ.2 (tab x α β m)) := fun h => hrr h.1
        rw [if_neg hline] at h
        rw [if_neg hcross, if_neg hrr]
        simp at h ⊢
        exact_mod_cast h
  have hcoeffsum : ∑ m : Fin 4,
      (if dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0 then (2 : ℤ)
       else if rr θ.1 θ.2 (tab x α β m) = 0 then 1 else 0) =
      2 * ncross x α β θ + nrr0 x α β θ := by
    have hsplit : ∀ m : Fin 4,
        (if dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0 then (2 : ℤ)
         else if rr θ.1 θ.2 (tab x α β m) = 0 then 1 else 0) =
        (if dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0
          then 2 else 0) +
        (if rr θ.1 θ.2 (tab x α β m) = 0 then 1 else 0) := by
      intro m
      by_cases hcross : dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0
      · rw [if_pos hcross, if_pos hcross, if_neg hcross.2]
        ring
      · rw [if_neg hcross, if_neg hcross]
        ring
    rw [Finset.sum_congr rfl (fun m _ => hsplit m), Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter]
      simp [ncross, Finset.sum_const, nsmul_eq_mul]
      ring
    · rw [← Finset.sum_filter]
      simp [nrr0]
  have hstar := card_starSet_le hx hBL
  have hstar' : (#(starSet x α β θ) : ℤ) ≤
      ∑ m : Fin 4, (#(centre x α β θ m) : ℤ) := by
    have h : (#(starSet x α β θ) : ℤ) ≤
        ((∑ m : Fin 4, #(centre x α β θ m) : ℕ) : ℤ) := by exact_mod_cast hstar
    push_cast at h
    exact h
  refine hstar'.trans ?_
  rw [Fin.sum_univ_four] at hcoeffsum ⊢
  have h0 := hcentre 0
  have h1 := hcentre 1
  have h2 := hcentre 2
  have h3 := hcentre 3
  push_cast
  push_cast at hcoeffsum
  nlinarith [h0, h1, h2, h3, hcoeffsum,
    mul_nonneg (show (0 : ℤ) ≤ #(BLs θ α β) by positivity)
      (show (0 : ℤ) ≤ (Fintype.card F : ℤ) - 1 by
        have h4 : (4 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq
        omega)]

/-- Number of large partitions at `θ`. -/
private def largeCount (x α β : Fin 4 → F) (θ : F × F) : ℕ :=
  (if rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 then 1 else 0) +
  (if rr θ.1 θ.2 (pE x α β 0 2 1 3) = 0 then 1 else 0) +
  (if rr θ.1 θ.2 (pE x α β 0 3 1 2) = 0 then 1 else 0)

/-- Number of large partitions with `A* = 0` or `B* = 0` at `θ`. -/
private def badCount (x α β : Fin 4 → F) (θ : F × F) : ℕ :=
  (if rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 ∧
      (Ac θ (pE x α β 0 1 2 3) = 0 ∨ Bc θ (pE x α β 0 1 2 3) = 0)
    then 1 else 0) +
  (if rr θ.1 θ.2 (pE x α β 0 2 1 3) = 0 ∧
      (Ac θ (pE x α β 0 2 1 3) = 0 ∨ Bc θ (pE x α β 0 2 1 3) = 0)
    then 1 else 0) +
  (if rr θ.1 θ.2 (pE x α β 0 3 1 2) = 0 ∧
      (Ac θ (pE x α β 0 3 1 2) = 0 ∨ Bc θ (pE x α β 0 3 1 2) = 0)
    then 1 else 0)

/-- Number of large exactly-one partitions needing the extra `q`
(Class B, `|BL| = 2`) at `θ`. -/
private def extraCount (x α β : Fin 4 → F) (θ : F × F) : ℕ :=
  (if rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 ∧
      ((Ac θ (pE x α β 0 1 2 3) = 0 ∧ Bc θ (pE x α β 0 1 2 3) ≠ 0) ∨
       (Ac θ (pE x α β 0 1 2 3) ≠ 0 ∧ Bc θ (pE x α β 0 1 2 3) = 0)) ∧
      #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β then 1 else 0) +
  (if rr θ.1 θ.2 (pE x α β 0 2 1 3) = 0 ∧
      ((Ac θ (pE x α β 0 2 1 3) = 0 ∧ Bc θ (pE x α β 0 2 1 3) ≠ 0) ∨
       (Ac θ (pE x α β 0 2 1 3) ≠ 0 ∧ Bc θ (pE x α β 0 2 1 3) = 0)) ∧
      #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β then 1 else 0) +
  (if rr θ.1 θ.2 (pE x α β 0 3 1 2) = 0 ∧
      ((Ac θ (pE x α β 0 3 1 2) = 0 ∧ Bc θ (pE x α β 0 3 1 2) ≠ 0) ∨
       (Ac θ (pE x α β 0 3 1 2) ≠ 0 ∧ Bc θ (pE x α β 0 3 1 2) = 0)) ∧
      #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β then 1 else 0)

/-- Per-partition intersection bound in indicator form. -/
private theorem part_inter_bound (hx : Function.Injective x) (hInd : Ind α β)
    (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s) :
    (#(Ev x α β θ m n ∩ Ev x α β θ r s) : ℤ) ≤
      (#(BLs θ α β) + 2) +
        (if rr θ.1 θ.2 (pE x α β m n r s) = 0 then 1 else 0) *
          (#(BLs θ α β) * ((Fintype.card F : ℤ) - 1) - (#(BLs θ α β) + 2)) +
        (if rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
            (Ac θ (pE x α β m n r s) = 0 ∨ Bc θ (pE x α β m n r s) = 0)
          then 1 else 0) *
          ((2 * Fintype.card F - 2) -
            #(BLs θ α β) * ((Fintype.card F : ℤ) - 1)) +
        (if rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
            ((Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
             (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) ∧
            #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β then 1 else 0) *
          Fintype.card F := by
  classical
  obtain ⟨k, -, -, hkdt, -⟩ := exists_two_dt_ne hndt
  have hb2 : #(BLs θ α β) ≤ 2 := card_BLs_le hx hInd hkdt
  obtain ⟨hsmall, hboth, hone, hzero⟩ :=
    part_inter_cases hx hInd hR0 hndt hq hmn hmr hms hnr hns hrs
  have hq' : (4 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq
  by_cases hlarge : rr θ.1 θ.2 (pE x α β m n r s) = 0
  · rw [if_pos hlarge]
    by_cases hA : Ac θ (pE x α β m n r s) = 0
    · by_cases hB : Bc θ (pE x α β m n r s) = 0
      · -- both zero
        have hbad : rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
            (Ac θ (pE x α β m n r s) = 0 ∨ Bc θ (pE x α β m n r s) = 0) :=
          ⟨hlarge, Or.inl hA⟩
        have hextra : ¬ (rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
            ((Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
             (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) ∧
            #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β) := by
          rintro ⟨-, hone', -, -⟩
          rcases hone' with ⟨-, hB'⟩ | ⟨hA', -⟩
          · exact hB' hB
          · exact hA' hA
        rw [if_pos hbad, if_neg hextra]
        have hI := hzero hlarge hA hB
        have h1 : 2 ≤ 2 * Fintype.card F := by omega
        zify [h1] at hI
        push_cast at hI
        linarith
      · -- exactly one, A = 0
        have hone' : (Ac θ (pE x α β m n r s) = 0 ∧
              Bc θ (pE x α β m n r s) ≠ 0) ∨
            (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0) :=
          Or.inl ⟨hA, hB⟩
        have hbad : rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
            (Ac θ (pE x α β m n r s) = 0 ∨ Bc θ (pE x α β m n r s) = 0) :=
          ⟨hlarge, Or.inl hA⟩
        rw [if_pos hbad]
        obtain ⟨hIcrude, hIimp⟩ := hone hlarge hone'
        by_cases hb : #(BLs θ α β) = 2
        · by_cases hd : 0 < ndt0 x α β
          · have hextra : rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
                ((Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
                 (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) ∧
                #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β := ⟨hlarge, hone', hb, hd⟩
            rw [if_pos hextra]
            have hI := hIimp (by omega)
            have h1 : 1 ≤ Fintype.card F := by omega
            have h2 : 2 ≤ Fintype.card F := by omega
            rw [hb] at hI
            zify [h1, h2] at hI
            push_cast at hI
            rw [hb]
            push_cast
            linarith
          · -- dt-all compensation: |BL| ≤ 1, contradiction
            have hd0 : ndt0 x α β = 0 := by omega
            have hdtall : ∀ k : Fin 4, dt (tab x α β k) ≠ 0 := by
              intro k hk
              have hmem : k ∈ univ.filter (fun k : Fin 4 => dt (tab x α β k) = 0) := by
                simp [hk]
              have : 0 < ndt0 x α β := by
                unfold ndt0
                exact Finset.card_pos.mpr ⟨k, hmem⟩
              omega
            have hb1 := card_BLs_le_one_of_exactly_one hx hInd hR0 hdtall hlarge hone'
            omega
        · have hextra : ¬ (rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
              ((Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
               (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) ∧
              #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β) := fun h => hb h.2.2.1
          rw [if_neg hextra]
          have h1 : 1 ≤ Fintype.card F := by omega
          have h2 : 2 ≤ Fintype.card F := by omega
          by_cases hb0 : #(BLs θ α β) = 0
          · rw [hb0] at hIcrude
            simp at hIcrude
            zify [h1] at hIcrude
            push_cast at hIcrude
            rw [hb0]
            push_cast
            linarith
          · have hI := hIimp (by omega)
            have hb1 : #(BLs θ α β) = 1 := by omega
            rw [hb1] at hI
            zify [h1, h2] at hI
            push_cast at hI
            rw [hb1]
            push_cast
            linarith
    · by_cases hB : Bc θ (pE x α β m n r s) = 0
      · -- exactly one, B = 0 (symmetric)
        have hone' : (Ac θ (pE x α β m n r s) = 0 ∧
              Bc θ (pE x α β m n r s) ≠ 0) ∨
            (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0) :=
          Or.inr ⟨hA, hB⟩
        have hbad : rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
            (Ac θ (pE x α β m n r s) = 0 ∨ Bc θ (pE x α β m n r s) = 0) :=
          ⟨hlarge, Or.inr hB⟩
        rw [if_pos hbad]
        obtain ⟨hIcrude, hIimp⟩ := hone hlarge hone'
        by_cases hb : #(BLs θ α β) = 2
        · by_cases hd : 0 < ndt0 x α β
          · have hextra : rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
                ((Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
                 (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) ∧
                #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β := ⟨hlarge, hone', hb, hd⟩
            rw [if_pos hextra]
            have hI := hIimp (by omega)
            have h1 : 1 ≤ Fintype.card F := by omega
            have h2 : 2 ≤ Fintype.card F := by omega
            rw [hb] at hI
            zify [h1, h2] at hI
            push_cast at hI
            rw [hb]
            push_cast
            linarith
          · have hd0 : ndt0 x α β = 0 := by omega
            have hdtall : ∀ k : Fin 4, dt (tab x α β k) ≠ 0 := by
              intro k hk
              have hmem : k ∈ univ.filter (fun k : Fin 4 => dt (tab x α β k) = 0) := by
                simp [hk]
              have : 0 < ndt0 x α β := by
                unfold ndt0
                exact Finset.card_pos.mpr ⟨k, hmem⟩
              omega
            have hb1 := card_BLs_le_one_of_exactly_one hx hInd hR0 hdtall hlarge hone'
            omega
        · have hextra : ¬ (rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
              ((Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
               (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) ∧
              #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β) := fun h => hb h.2.2.1
          rw [if_neg hextra]
          have h1 : 1 ≤ Fintype.card F := by omega
          have h2 : 2 ≤ Fintype.card F := by omega
          by_cases hb0 : #(BLs θ α β) = 0
          · rw [hb0] at hIcrude
            simp at hIcrude
            zify [h1] at hIcrude
            push_cast at hIcrude
            rw [hb0]
            push_cast
            linarith
          · have hI := hIimp (by omega)
            have hb1 : #(BLs θ α β) = 1 := by omega
            rw [hb1] at hI
            zify [h1, h2] at hI
            push_cast at hI
            rw [hb1]
            push_cast
            linarith
      · -- both nonzero
        have hbad : ¬ (rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
            (Ac θ (pE x α β m n r s) = 0 ∨ Bc θ (pE x α β m n r s) = 0)) := by
          rintro ⟨-, hA' | hB'⟩
          · exact hA hA'
          · exact hB hB'
        have hextra : ¬ (rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
            ((Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
             (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) ∧
            #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β) := by
          rintro ⟨-, hone', -, -⟩
          rcases hone' with ⟨hA', -⟩ | ⟨-, hB'⟩
          · exact hA hA'
          · exact hB hB'
        rw [if_neg hbad, if_neg hextra]
        have hI := hboth hlarge hA hB
        have h1 : 1 ≤ Fintype.card F := by omega
        zify [h1] at hI
        push_cast at hI
        linarith
  · -- small
    have hbad : ¬ (rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
        (Ac θ (pE x α β m n r s) = 0 ∨ Bc θ (pE x α β m n r s) = 0)) :=
      fun h => hlarge h.1
    have hextra : ¬ (rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
        ((Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
         (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) ∧
        #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β) := fun h => hlarge h.1
    rw [if_neg hlarge, if_neg hbad, if_neg hextra]
    have hI := hsmall hlarge
    have hI' : (#(Ev x α β θ m n ∩ Ev x α β θ r s) : ℤ) ≤
        #(BLs θ α β) + 2 := by exact_mod_cast hI
    linarith

/-- `Isum` bound in terms of large/bad/extra counts. -/
private theorem Isum_le (hx : Function.Injective x) (hInd : Ind α β)
    (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F) :
    (Isum x α β θ : ℤ) ≤
      3 * (#(BLs θ α β) + 2) +
        largeCount x α β θ *
          (#(BLs θ α β) * ((Fintype.card F : ℤ) - 1) - (#(BLs θ α β) + 2)) +
        badCount x α β θ *
          ((2 * Fintype.card F - 2) -
            #(BLs θ α β) * ((Fintype.card F : ℤ) - 1)) +
        extraCount x α β θ * Fintype.card F := by
  classical
  have h0 := part_inter_bound hx hInd hR0 hndt hq
    (m := 0) (n := 1) (r := 2) (s := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h1 := part_inter_bound hx hInd hR0 hndt hq
    (m := 0) (n := 2) (r := 1) (s := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h2 := part_inter_bound hx hInd hR0 hndt hq
    (m := 0) (n := 3) (r := 1) (s := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  unfold Isum largeCount badCount extraCount
  push_cast
  push_cast at h0 h1 h2
  linarith


private theorem perThetaArith0 (q d c r b L bad extra loss ab0 : ℤ) (hq : 4 ≤ q)
    (hd : d = 0 ∨ d = 1 ∨ d = 2) (hc : c = 0 ∨ c = 1 ∨ c = 2) (hcd : c ≤ d)
    (hr : r = 0 ∨ r = 1) (hdcr : d ≤ c + r)
    (hb : b = 0 ∨ b = 1 ∨ b = 2)
    (hL0 : 0 ≤ L) (hL3 : L ≤ 3) (hLr : L ≤ 3 * (1 - r)) (hbad0 : 0 ≤ bad) (hbadL : bad ≤ L)
    (hextra0 : 0 ≤ extra) (hextraL : extra ≤ L)
    (hextra1 : extra ≤ d * L) (hextra2 : extra ≤ (b - 1) ^ 2 * L)
    (hq4d0 : b ≤ 1 + (q - 4) + d)
    (hq4d1a : b ≤ 1 + (q - 4) + c + (1 - r) + (d - 1) ^ 2)
    (hq4d1b : b ≤ 1 + (q - 4) + (3 - L) + (d - 1) ^ 2)
    (hqLcases : (L = 0 ∧ q * L = 0) ∨ (L = 1 ∧ q * L = q) ∨ (L = 2 ∧ q * L = 2 * q) ∨ (L = 3 ∧ q * L = 3 * q))
    (hqbadcases : (bad = 0 ∧ q * bad = 0) ∨ (bad = 1 ∧ q * bad = q) ∨ (bad = 2 ∧ q * bad = 2 * q) ∨ (bad = 3 ∧ q * bad = 3 * q))
    (hqextracases : (extra = 0 ∧ q * extra = 0) ∨ (extra = 1 ∧ q * extra = q) ∨ (extra = 2 ∧ q * extra = 2 * q) ∨ (extra = 3 ∧ q * extra = 3 * q))
    (hqextra_d : q * extra ≤ d * (q * L))
    (hqextra_b : q * extra ≤ (b - 1) ^ 2 * (q * L))
    (hcase : loss = 0 ∧ L ≤ 1) :
    6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r) -
      (3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
        bad * ((2 * q - 2) - b * (q - 1)) + extra * q) -
      2 * ((2 * c + r) * b * (q - 1)) - 2 * b ≥
      6 * q ^ 2 - 17 * q + 11 - loss := by
  have hq2 : 4 * q ≤ q ^ 2 := by nlinarith [hq]
  have hq2b : 9 * q - 20 ≤ q ^ 2 := by
    rcases eq_or_lt_of_le hq with rfl | hq5
    · norm_num
    · nlinarith [hq5, sq_nonneg (q - 5)]
  have hbadq : bad * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hbadL (by omega)
  have hextraq : extra * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hextraL (by omega)
  have hLq : L * q ≤ 3 * q :=
    mul_le_mul_of_nonneg_right hL3 (by omega)
  have hqbad : q * bad ≤ q * L :=
    mul_le_mul_of_nonneg_left hbadL (by omega)
  have hqextra : q * extra ≤ q * L :=
    mul_le_mul_of_nonneg_left hextraL (by omega)
  have hqL : q * L ≤ 3 * q := by
    have h := mul_le_mul_of_nonneg_left hL3 (by omega : (0:ℤ) ≤ q)
    linarith
  have hcommL : q * L = L * q := by ring
  have hcommbad : q * bad = bad * q := by ring
  have hcommextra : q * extra = extra * q := by ring
  have hqLnn : 0 ≤ q * L := mul_nonneg (by omega) hL0
  have hqbadnn : 0 ≤ q * bad := mul_nonneg (by omega) hbad0
  have hqextrann : 0 ≤ q * extra := mul_nonneg (by omega) hextra0
  rcases hd with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hcase with ⟨rfl, hL⟩ <;>
    (try simp only [max_def]) <;> (try split_ifs) <;> ring_nf <;> omega

private theorem perThetaArith1 (q d c r b L bad extra loss ab0 : ℤ) (hq : 4 ≤ q)
    (hd : d = 0 ∨ d = 1 ∨ d = 2) (hc : c = 0 ∨ c = 1 ∨ c = 2) (hcd : c ≤ d)
    (hr : r = 0 ∨ r = 1) (hdcr : d ≤ c + r)
    (hb : b = 0 ∨ b = 1 ∨ b = 2)
    (hL0 : 0 ≤ L) (hL3 : L ≤ 3) (hLr : L ≤ 3 * (1 - r)) (hbad0 : 0 ≤ bad) (hbadL : bad ≤ L)
    (hextra0 : 0 ≤ extra) (hextraL : extra ≤ L)
    (hextra1 : extra ≤ d * L) (hextra2 : extra ≤ (b - 1) ^ 2 * L)
    (hq4d0 : b ≤ 1 + (q - 4) + d)
    (hq4d1a : b ≤ 1 + (q - 4) + c + (1 - r) + (d - 1) ^ 2)
    (hq4d1b : b ≤ 1 + (q - 4) + (3 - L) + (d - 1) ^ 2)
    (hqLcases : (L = 0 ∧ q * L = 0) ∨ (L = 1 ∧ q * L = q) ∨ (L = 2 ∧ q * L = 2 * q) ∨ (L = 3 ∧ q * L = 3 * q))
    (hqbadcases : (bad = 0 ∧ q * bad = 0) ∨ (bad = 1 ∧ q * bad = q) ∨ (bad = 2 ∧ q * bad = 2 * q) ∨ (bad = 3 ∧ q * bad = 3 * q))
    (hqextracases : (extra = 0 ∧ q * extra = 0) ∨ (extra = 1 ∧ q * extra = q) ∨ (extra = 2 ∧ q * extra = 2 * q) ∨ (extra = 3 ∧ q * extra = 3 * q))
    (hqextra_d : q * extra ≤ d * (q * L))
    (hqextra_b : q * extra ≤ (b - 1) ^ 2 * (q * L))
    (hcase : d = 0 ∧ L = 2 ∧ loss = max 0 (9 - q)) :
    6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r) -
      (3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
        bad * ((2 * q - 2) - b * (q - 1)) + extra * q) -
      2 * ((2 * c + r) * b * (q - 1)) - 2 * b ≥
      6 * q ^ 2 - 17 * q + 11 - loss := by
  have hq2 : 4 * q ≤ q ^ 2 := by nlinarith [hq]
  have hq2b : 9 * q - 20 ≤ q ^ 2 := by
    rcases eq_or_lt_of_le hq with rfl | hq5
    · norm_num
    · nlinarith [hq5, sq_nonneg (q - 5)]
  have hbadq : bad * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hbadL (by omega)
  have hextraq : extra * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hextraL (by omega)
  have hLq : L * q ≤ 3 * q :=
    mul_le_mul_of_nonneg_right hL3 (by omega)
  have hqbad : q * bad ≤ q * L :=
    mul_le_mul_of_nonneg_left hbadL (by omega)
  have hqextra : q * extra ≤ q * L :=
    mul_le_mul_of_nonneg_left hextraL (by omega)
  have hqL : q * L ≤ 3 * q := by
    have h := mul_le_mul_of_nonneg_left hL3 (by omega : (0:ℤ) ≤ q)
    linarith
  have hcommL : q * L = L * q := by ring
  have hcommbad : q * bad = bad * q := by ring
  have hcommextra : q * extra = extra * q := by ring
  have hqLnn : 0 ≤ q * L := mul_nonneg (by omega) hL0
  have hqbadnn : 0 ≤ q * bad := mul_nonneg (by omega) hbad0
  have hqextrann : 0 ≤ q * extra := mul_nonneg (by omega) hextra0
  rcases hd with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hcase with ⟨hd0, rfl, rfl⟩ <;>
    (try simp only [max_def]) <;> (try split_ifs) <;> ring_nf <;> omega

private theorem perThetaArith2 (q d c r b L bad extra loss ab0 : ℤ) (hq : 4 ≤ q)
    (hd : d = 0 ∨ d = 1 ∨ d = 2) (hc : c = 0 ∨ c = 1 ∨ c = 2) (hcd : c ≤ d)
    (hr : r = 0 ∨ r = 1) (hdcr : d ≤ c + r)
    (hb : b = 0 ∨ b = 1 ∨ b = 2)
    (hL0 : 0 ≤ L) (hL3 : L ≤ 3) (hLr : L ≤ 3 * (1 - r)) (hbad0 : 0 ≤ bad) (hbadL : bad ≤ L)
    (hextra0 : 0 ≤ extra) (hextraL : extra ≤ L)
    (hextra1 : extra ≤ d * L) (hextra2 : extra ≤ (b - 1) ^ 2 * L)
    (hq4d0 : b ≤ 1 + (q - 4) + d)
    (hq4d1a : b ≤ 1 + (q - 4) + c + (1 - r) + (d - 1) ^ 2)
    (hq4d1b : b ≤ 1 + (q - 4) + (3 - L) + (d - 1) ^ 2)
    (hqLcases : (L = 0 ∧ q * L = 0) ∨ (L = 1 ∧ q * L = q) ∨ (L = 2 ∧ q * L = 2 * q) ∨ (L = 3 ∧ q * L = 3 * q))
    (hqbadcases : (bad = 0 ∧ q * bad = 0) ∨ (bad = 1 ∧ q * bad = q) ∨ (bad = 2 ∧ q * bad = 2 * q) ∨ (bad = 3 ∧ q * bad = 3 * q))
    (hqextracases : (extra = 0 ∧ q * extra = 0) ∨ (extra = 1 ∧ q * extra = q) ∨ (extra = 2 ∧ q * extra = 2 * q) ∨ (extra = 3 ∧ q * extra = 3 * q))
    (hqextra_d : q * extra ≤ d * (q * L))
    (hqextra_b : q * extra ≤ (b - 1) ^ 2 * (q * L))
    (hcase : loss = 0 ∧ L = 0) :
    6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r) -
      (3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
        bad * ((2 * q - 2) - b * (q - 1)) + extra * q) -
      2 * ((2 * c + r) * b * (q - 1)) - 2 * b ≥
      6 * q ^ 2 - 17 * q + 11 - loss := by
  have hq2 : 4 * q ≤ q ^ 2 := by nlinarith [hq]
  have hq2b : 9 * q - 20 ≤ q ^ 2 := by
    rcases eq_or_lt_of_le hq with rfl | hq5
    · norm_num
    · nlinarith [hq5, sq_nonneg (q - 5)]
  have hbadq : bad * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hbadL (by omega)
  have hextraq : extra * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hextraL (by omega)
  have hLq : L * q ≤ 3 * q :=
    mul_le_mul_of_nonneg_right hL3 (by omega)
  have hqbad : q * bad ≤ q * L :=
    mul_le_mul_of_nonneg_left hbadL (by omega)
  have hqextra : q * extra ≤ q * L :=
    mul_le_mul_of_nonneg_left hextraL (by omega)
  have hqL : q * L ≤ 3 * q := by
    have h := mul_le_mul_of_nonneg_left hL3 (by omega : (0:ℤ) ≤ q)
    linarith
  have hcommL : q * L = L * q := by ring
  have hcommbad : q * bad = bad * q := by ring
  have hcommextra : q * extra = extra * q := by ring
  have hqLnn : 0 ≤ q * L := mul_nonneg (by omega) hL0
  have hqbadnn : 0 ≤ q * bad := mul_nonneg (by omega) hbad0
  have hqextrann : 0 ≤ q * extra := mul_nonneg (by omega) hextra0
  rcases hd with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hcase with ⟨rfl, rfl⟩ <;>
    (try simp only [max_def]) <;> (try split_ifs) <;> ring_nf <;> omega

private theorem perThetaArith3 (q d c r b L bad extra loss ab0 : ℤ) (hq : 4 ≤ q)
    (hd : d = 0 ∨ d = 1 ∨ d = 2) (hc : c = 0 ∨ c = 1 ∨ c = 2) (hcd : c ≤ d)
    (hr : r = 0 ∨ r = 1) (hdcr : d ≤ c + r)
    (hb : b = 0 ∨ b = 1 ∨ b = 2)
    (hL0 : 0 ≤ L) (hL3 : L ≤ 3) (hLr : L ≤ 3 * (1 - r)) (hbad0 : 0 ≤ bad) (hbadL : bad ≤ L)
    (hextra0 : 0 ≤ extra) (hextraL : extra ≤ L)
    (hextra1 : extra ≤ d * L) (hextra2 : extra ≤ (b - 1) ^ 2 * L)
    (hq4d0 : b ≤ 1 + (q - 4) + d)
    (hq4d1a : b ≤ 1 + (q - 4) + c + (1 - r) + (d - 1) ^ 2)
    (hq4d1b : b ≤ 1 + (q - 4) + (3 - L) + (d - 1) ^ 2)
    (hqLcases : (L = 0 ∧ q * L = 0) ∨ (L = 1 ∧ q * L = q) ∨ (L = 2 ∧ q * L = 2 * q) ∨ (L = 3 ∧ q * L = 3 * q))
    (hqbadcases : (bad = 0 ∧ q * bad = 0) ∨ (bad = 1 ∧ q * bad = q) ∨ (bad = 2 ∧ q * bad = 2 * q) ∨ (bad = 3 ∧ q * bad = 3 * q))
    (hqextracases : (extra = 0 ∧ q * extra = 0) ∨ (extra = 1 ∧ q * extra = q) ∨ (extra = 2 ∧ q * extra = 2 * q) ∨ (extra = 3 ∧ q * extra = 3 * q))
    (hqextra_d : q * extra ≤ d * (q * L))
    (hqextra_b : q * extra ≤ (b - 1) ^ 2 * (q * L))
    (hcase : loss = 0 ∧ L = 3 ∧ d ≠ 0) :
    6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r) -
      (3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
        bad * ((2 * q - 2) - b * (q - 1)) + extra * q) -
      2 * ((2 * c + r) * b * (q - 1)) - 2 * b ≥
      6 * q ^ 2 - 17 * q + 11 - loss := by
  have hq2 : 4 * q ≤ q ^ 2 := by nlinarith [hq]
  have hq2b : 9 * q - 20 ≤ q ^ 2 := by
    rcases eq_or_lt_of_le hq with rfl | hq5
    · norm_num
    · nlinarith [hq5, sq_nonneg (q - 5)]
  have hbadq : bad * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hbadL (by omega)
  have hextraq : extra * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hextraL (by omega)
  have hLq : L * q ≤ 3 * q :=
    mul_le_mul_of_nonneg_right hL3 (by omega)
  have hqbad : q * bad ≤ q * L :=
    mul_le_mul_of_nonneg_left hbadL (by omega)
  have hqextra : q * extra ≤ q * L :=
    mul_le_mul_of_nonneg_left hextraL (by omega)
  have hqL : q * L ≤ 3 * q := by
    have h := mul_le_mul_of_nonneg_left hL3 (by omega : (0:ℤ) ≤ q)
    linarith
  have hcommL : q * L = L * q := by ring
  have hcommbad : q * bad = bad * q := by ring
  have hcommextra : q * extra = extra * q := by ring
  have hqLnn : 0 ≤ q * L := mul_nonneg (by omega) hL0
  have hqbadnn : 0 ≤ q * bad := mul_nonneg (by omega) hbad0
  have hqextrann : 0 ≤ q * extra := mul_nonneg (by omega) hextra0
  rcases hd with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hcase with ⟨rfl, rfl, hd0⟩ <;>
    (try simp only [max_def]) <;> (try split_ifs) <;> ring_nf <;> omega

private theorem perThetaArith4 (q d c r b L bad extra loss ab0 : ℤ) (hq : 4 ≤ q)
    (hd : d = 0 ∨ d = 1 ∨ d = 2) (hc : c = 0 ∨ c = 1 ∨ c = 2) (hcd : c ≤ d)
    (hr : r = 0 ∨ r = 1) (hdcr : d ≤ c + r)
    (hb : b = 0 ∨ b = 1 ∨ b = 2)
    (hL0 : 0 ≤ L) (hL3 : L ≤ 3) (hLr : L ≤ 3 * (1 - r)) (hbad0 : 0 ≤ bad) (hbadL : bad ≤ L)
    (hextra0 : 0 ≤ extra) (hextraL : extra ≤ L)
    (hextra1 : extra ≤ d * L) (hextra2 : extra ≤ (b - 1) ^ 2 * L)
    (hq4d0 : b ≤ 1 + (q - 4) + d)
    (hq4d1a : b ≤ 1 + (q - 4) + c + (1 - r) + (d - 1) ^ 2)
    (hq4d1b : b ≤ 1 + (q - 4) + (3 - L) + (d - 1) ^ 2)
    (hqLcases : (L = 0 ∧ q * L = 0) ∨ (L = 1 ∧ q * L = q) ∨ (L = 2 ∧ q * L = 2 * q) ∨ (L = 3 ∧ q * L = 3 * q))
    (hqbadcases : (bad = 0 ∧ q * bad = 0) ∨ (bad = 1 ∧ q * bad = q) ∨ (bad = 2 ∧ q * bad = 2 * q) ∨ (bad = 3 ∧ q * bad = 3 * q))
    (hqextracases : (extra = 0 ∧ q * extra = 0) ∨ (extra = 1 ∧ q * extra = q) ∨ (extra = 2 ∧ q * extra = 2 * q) ∨ (extra = 3 ∧ q * extra = 3 * q))
    (hqextra_d : q * extra ≤ d * (q * L))
    (hqextra_b : q * extra ≤ (b - 1) ^ 2 * (q * L))
    (hcase : d = 0 ∧ L = 3 ∧ q ≠ 4 ∧ loss = q + 3) :
    6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r) -
      (3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
        bad * ((2 * q - 2) - b * (q - 1)) + extra * q) -
      2 * ((2 * c + r) * b * (q - 1)) - 2 * b ≥
      6 * q ^ 2 - 17 * q + 11 - loss := by
  have hq2 : 4 * q ≤ q ^ 2 := by nlinarith [hq]
  have hq2b : 9 * q - 20 ≤ q ^ 2 := by
    rcases eq_or_lt_of_le hq with rfl | hq5
    · norm_num
    · nlinarith [hq5, sq_nonneg (q - 5)]
  have hbadq : bad * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hbadL (by omega)
  have hextraq : extra * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hextraL (by omega)
  have hLq : L * q ≤ 3 * q :=
    mul_le_mul_of_nonneg_right hL3 (by omega)
  have hqbad : q * bad ≤ q * L :=
    mul_le_mul_of_nonneg_left hbadL (by omega)
  have hqextra : q * extra ≤ q * L :=
    mul_le_mul_of_nonneg_left hextraL (by omega)
  have hqL : q * L ≤ 3 * q := by
    have h := mul_le_mul_of_nonneg_left hL3 (by omega : (0:ℤ) ≤ q)
    linarith
  have hcommL : q * L = L * q := by ring
  have hcommbad : q * bad = bad * q := by ring
  have hcommextra : q * extra = extra * q := by ring
  have hqLnn : 0 ≤ q * L := mul_nonneg (by omega) hL0
  have hqbadnn : 0 ≤ q * bad := mul_nonneg (by omega) hbad0
  have hqextrann : 0 ≤ q * extra := mul_nonneg (by omega) hextra0
  rcases hd with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hcase with ⟨hd0, rfl, hq4, rfl⟩ <;>
    (try simp only [max_def]) <;> (try split_ifs) <;> ring_nf <;> omega

private theorem perThetaArith5 (q d c r b L bad extra loss ab0 : ℤ) (hq : 4 ≤ q)
    (hd : d = 0 ∨ d = 1 ∨ d = 2) (hc : c = 0 ∨ c = 1 ∨ c = 2) (hcd : c ≤ d)
    (hr : r = 0 ∨ r = 1) (hdcr : d ≤ c + r)
    (hb : b = 0 ∨ b = 1 ∨ b = 2)
    (hL0 : 0 ≤ L) (hL3 : L ≤ 3) (hLr : L ≤ 3 * (1 - r)) (hbad0 : 0 ≤ bad) (hbadL : bad ≤ L)
    (hextra0 : 0 ≤ extra) (hextraL : extra ≤ L)
    (hextra1 : extra ≤ d * L) (hextra2 : extra ≤ (b - 1) ^ 2 * L)
    (hq4d0 : b ≤ 1 + (q - 4) + d)
    (hq4d1a : b ≤ 1 + (q - 4) + c + (1 - r) + (d - 1) ^ 2)
    (hq4d1b : b ≤ 1 + (q - 4) + (3 - L) + (d - 1) ^ 2)
    (hqLcases : (L = 0 ∧ q * L = 0) ∨ (L = 1 ∧ q * L = q) ∨ (L = 2 ∧ q * L = 2 * q) ∨ (L = 3 ∧ q * L = 3 * q))
    (hqbadcases : (bad = 0 ∧ q * bad = 0) ∨ (bad = 1 ∧ q * bad = q) ∨ (bad = 2 ∧ q * bad = 2 * q) ∨ (bad = 3 ∧ q * bad = 3 * q))
    (hqextracases : (extra = 0 ∧ q * extra = 0) ∨ (extra = 1 ∧ q * extra = q) ∨ (extra = 2 ∧ q * extra = 2 * q) ∨ (extra = 3 ∧ q * extra = 3 * q))
    (hqextra_d : q * extra ≤ d * (q * L))
    (hqextra_b : q * extra ≤ (b - 1) ^ 2 * (q * L))
    (hcase : d = 0 ∧ L = 3 ∧ q = 4 ∧ ab0 = 1 ∧ loss = 5) :
    6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r) -
      (3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
        bad * ((2 * q - 2) - b * (q - 1)) + extra * q) -
      2 * ((2 * c + r) * b * (q - 1)) - 2 * b ≥
      6 * q ^ 2 - 17 * q + 11 - loss := by
  have hq2 : 4 * q ≤ q ^ 2 := by nlinarith [hq]
  have hq2b : 9 * q - 20 ≤ q ^ 2 := by
    rcases eq_or_lt_of_le hq with rfl | hq5
    · norm_num
    · nlinarith [hq5, sq_nonneg (q - 5)]
  have hbadq : bad * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hbadL (by omega)
  have hextraq : extra * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hextraL (by omega)
  have hLq : L * q ≤ 3 * q :=
    mul_le_mul_of_nonneg_right hL3 (by omega)
  have hqbad : q * bad ≤ q * L :=
    mul_le_mul_of_nonneg_left hbadL (by omega)
  have hqextra : q * extra ≤ q * L :=
    mul_le_mul_of_nonneg_left hextraL (by omega)
  have hqL : q * L ≤ 3 * q := by
    have h := mul_le_mul_of_nonneg_left hL3 (by omega : (0:ℤ) ≤ q)
    linarith
  have hcommL : q * L = L * q := by ring
  have hcommbad : q * bad = bad * q := by ring
  have hcommextra : q * extra = extra * q := by ring
  have hqLnn : 0 ≤ q * L := mul_nonneg (by omega) hL0
  have hqbadnn : 0 ≤ q * bad := mul_nonneg (by omega) hbad0
  have hqextrann : 0 ≤ q * extra := mul_nonneg (by omega) hextra0
  rcases hd with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hcase with ⟨hd0, rfl, hq4, -, rfl⟩ <;>
    (try simp only [max_def]) <;> (try split_ifs) <;> ring_nf <;> omega

private theorem perThetaArith6 (q d c r b L bad extra loss ab0 : ℤ) (hq : 4 ≤ q)
    (hd : d = 0 ∨ d = 1 ∨ d = 2) (hc : c = 0 ∨ c = 1 ∨ c = 2) (hcd : c ≤ d)
    (hr : r = 0 ∨ r = 1) (hdcr : d ≤ c + r)
    (hb : b = 0 ∨ b = 1 ∨ b = 2)
    (hL0 : 0 ≤ L) (hL3 : L ≤ 3) (hLr : L ≤ 3 * (1 - r)) (hbad0 : 0 ≤ bad) (hbadL : bad ≤ L)
    (hextra0 : 0 ≤ extra) (hextraL : extra ≤ L)
    (hextra1 : extra ≤ d * L) (hextra2 : extra ≤ (b - 1) ^ 2 * L)
    (hq4d0 : b ≤ 1 + (q - 4) + d)
    (hq4d1a : b ≤ 1 + (q - 4) + c + (1 - r) + (d - 1) ^ 2)
    (hq4d1b : b ≤ 1 + (q - 4) + (3 - L) + (d - 1) ^ 2)
    (hqLcases : (L = 0 ∧ q * L = 0) ∨ (L = 1 ∧ q * L = q) ∨ (L = 2 ∧ q * L = 2 * q) ∨ (L = 3 ∧ q * L = 3 * q))
    (hqbadcases : (bad = 0 ∧ q * bad = 0) ∨ (bad = 1 ∧ q * bad = q) ∨ (bad = 2 ∧ q * bad = 2 * q) ∨ (bad = 3 ∧ q * bad = 3 * q))
    (hqextracases : (extra = 0 ∧ q * extra = 0) ∨ (extra = 1 ∧ q * extra = q) ∨ (extra = 2 ∧ q * extra = 2 * q) ∨ (extra = 3 ∧ q * extra = 3 * q))
    (hqextra_d : q * extra ≤ d * (q * L))
    (hqextra_b : q * extra ≤ (b - 1) ^ 2 * (q * L))
    (hcase : d = 0 ∧ L = 3 ∧ q = 4 ∧ ab0 = 0 ∧ bad = 0 ∧ loss = 0) :
    6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r) -
      (3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
        bad * ((2 * q - 2) - b * (q - 1)) + extra * q) -
      2 * ((2 * c + r) * b * (q - 1)) - 2 * b ≥
      6 * q ^ 2 - 17 * q + 11 - loss := by
  have hq2 : 4 * q ≤ q ^ 2 := by nlinarith [hq]
  have hq2b : 9 * q - 20 ≤ q ^ 2 := by
    rcases eq_or_lt_of_le hq with rfl | hq5
    · norm_num
    · nlinarith [hq5, sq_nonneg (q - 5)]
  have hbadq : bad * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hbadL (by omega)
  have hextraq : extra * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hextraL (by omega)
  have hLq : L * q ≤ 3 * q :=
    mul_le_mul_of_nonneg_right hL3 (by omega)
  have hqbad : q * bad ≤ q * L :=
    mul_le_mul_of_nonneg_left hbadL (by omega)
  have hqextra : q * extra ≤ q * L :=
    mul_le_mul_of_nonneg_left hextraL (by omega)
  have hqL : q * L ≤ 3 * q := by
    have h := mul_le_mul_of_nonneg_left hL3 (by omega : (0:ℤ) ≤ q)
    linarith
  have hcommL : q * L = L * q := by ring
  have hcommbad : q * bad = bad * q := by ring
  have hcommextra : q * extra = extra * q := by ring
  have hqLnn : 0 ≤ q * L := mul_nonneg (by omega) hL0
  have hqbadnn : 0 ≤ q * bad := mul_nonneg (by omega) hbad0
  have hqextrann : 0 ≤ q * extra := mul_nonneg (by omega) hextra0
  rcases hd with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hcase with ⟨hd0, rfl, hq4, -, rfl, rfl⟩ <;>
    (try simp only [max_def]) <;> (try split_ifs) <;> ring_nf <;> omega

private theorem largeCount_le_three : largeCount x α β θ ≤ 3 := by
  unfold largeCount
  split_ifs <;> omega

private theorem badCount_le_largeCount :
    badCount x α β θ ≤ largeCount x α β θ := by
  unfold badCount largeCount
  split_ifs <;> first | omega | (exfalso; tauto)

private theorem extraCount_le_largeCount :
    extraCount x α β θ ≤ largeCount x α β θ := by
  unfold extraCount largeCount
  split_ifs <;> first | omega | (exfalso; tauto)

private theorem extraCount_eq_zero_of_ndt0_eq_zero (hd : ndt0 x α β = 0) :
    extraCount x α β θ = 0 := by
  unfold extraCount
  split_ifs with h1 h2 h3 <;> first | omega | (exfalso; omega)

private theorem extraCount_eq_zero_of_bl_ne_two (hb : #(BLs θ α β) ≠ 2) :
    extraCount x α β θ = 0 := by
  unfold extraCount
  split_ifs with h1 h2 h3 <;> first | omega | (exfalso; tauto)

/-- Off R0, at most one table has `rr = 0`. -/
private theorem nrr0_le_one (hx : Function.Injective x) (hR0 : ¬ R0 θ α β) :
    nrr0 x α β θ ≤ 1 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.mp h
  simp only [nrr0, Finset.mem_filter, Finset.mem_univ, true_and] at hk hl
  rw [rr_tab] at hk hl
  apply hR0
  have hτ : (x 0 + x 1 + x 2 + x 3 - x k) ≠ (x 0 + x 1 + x 2 + x 3 - x l) := by
    intro hτ
    apply hkl
    apply hx
    linear_combination -hτ
  have hrrβ : rr θ.1 θ.2 β = 0 := by
    have hmul : ((x 0 + x 1 + x 2 + x 3 - x k) -
        (x 0 + x 1 + x 2 + x 3 - x l)) * rr θ.1 θ.2 β = 0 := by
      linear_combination hk - hl
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hτ)
  constructor
  · rw [hrrβ] at hk
    simpa using hk
  · exact hrrβ

private theorem ncross_le_ndt0 : ncross x α β θ ≤ ndt0 x α β := by
  unfold ncross ndt0
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.1

private theorem ndt0_le_ncross_add_nrr0 :
    ndt0 x α β ≤ ncross x α β θ + nrr0 x α β θ := by
  classical
  unfold ndt0 ncross nrr0
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk ⊢
  by_cases hrr : rr θ.1 θ.2 (tab x α β k) = 0
  · exact Or.inr hrr
  · exact Or.inl ⟨hk, hrr⟩

/-- If some table has `rr = 0` (off R0), no partition is large. -/
private theorem largeCount_eq_zero_of_nrr0_pos (hx : Function.Injective x)
    (hR0 : ¬ R0 θ α β) (hr : 0 < nrr0 x α β θ) :
    largeCount x α β θ = 0 := by
  classical
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hr
  simp only [nrr0, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  have h0 := no_large_of_rr_tab_zero hx hR0 hk
    (m := 0) (n := 1) (r := 2) (s := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h1 := no_large_of_rr_tab_zero hx hR0 hk
    (m := 0) (n := 2) (r := 1) (s := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h2 := no_large_of_rr_tab_zero hx hR0 hk
    (m := 0) (n := 3) (r := 1) (s := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  unfold largeCount
  rw [if_neg h0, if_neg h1, if_neg h2]

/-- 0-double domain: at most one large partition. -/
private theorem largeCount_le_one_of_no_coll (hx : Function.Injective x)
    (hR0 : ¬ R0 θ α β)
    (h0 : x 0 + x 1 ≠ x 2 + x 3) (h1 : x 0 + x 2 ≠ x 1 + x 3)
    (h2 : x 0 + x 3 ≠ x 1 + x 2) :
    largeCount x α β θ ≤ 1 := by
  classical
  have hδ01 : pDeltaPar x 0 1 2 3 ≠ pDeltaPar x 0 2 1 3 := by
    intro hδ
    exact h2 ((delta01_eq_iff hx h0 h1).mp hδ)
  have hδ02 : pDeltaPar x 0 1 2 3 ≠ pDeltaPar x 0 3 1 2 := by
    intro hδ
    exact h1 ((delta02_eq_iff hx h0 h2).mp hδ)
  have hδ12 : pDeltaPar x 0 2 1 3 ≠ pDeltaPar x 0 3 1 2 := by
    intro hδ
    exact h0 ((delta12_eq_iff hx h1 h2).mp hδ)
  have hnot01 := not_large_of_delta_ne hR0 h0 h1 hδ01
  have hnot02 := not_large_of_delta_ne hR0 h0 h2 hδ02
  have hnot12 := not_large_of_delta_ne hR0 h1 h2 hδ12
  unfold largeCount
  split_ifs with g0 g1 g2 <;> first | omega | (exfalso; tauto)

/-- A large collision partition and a large non-collision partition
cannot coexist off R0. -/
private theorem not_large_coll_and_noncoll (hR0 : ¬ R0 θ α β)
    {m n r s m' n' r' s' : Fin 4}
    (hcol : x m + x n = x r + x s) (hcol' : x m' + x n' ≠ x r' + x s') :
    ¬ (rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
      rr θ.1 θ.2 (pE x α β m' n' r' s') = 0) := by
  rintro ⟨h1, h2⟩
  rw [large_iff_of_coll hcol] at h1
  rw [large_iff_of_noncoll hcol'] at h2
  apply hR0
  constructor
  · rw [h1] at h2
    simpa using h2
  · exact h1

/-- 1-double domain: at most two large partitions. -/
private theorem largeCount_le_two_of_coll0 (hR0 : ¬ R0 θ α β)
    (h0 : x 0 + x 1 = x 2 + x 3) (h1 : x 0 + x 2 ≠ x 1 + x 3)
    (h2 : x 0 + x 3 ≠ x 1 + x 2) :
    largeCount x α β θ ≤ 2 := by
  classical
  have hnot1 := not_large_coll_and_noncoll hR0 h0 h1
  have hnot2 := not_large_coll_and_noncoll hR0 h0 h2
  unfold largeCount
  split_ifs with g0 g1 g2 <;> first | omega | (exfalso; tauto)

private theorem largeCount_le_two_of_coll1 (hR0 : ¬ R0 θ α β)
    (h0 : x 0 + x 1 ≠ x 2 + x 3) (h1 : x 0 + x 2 = x 1 + x 3)
    (h2 : x 0 + x 3 ≠ x 1 + x 2) :
    largeCount x α β θ ≤ 2 := by
  classical
  have hnot0 := not_large_coll_and_noncoll hR0 h1 h0
  have hnot2 := not_large_coll_and_noncoll hR0 h1 h2
  unfold largeCount
  split_ifs with g0 g1 g2 <;> first | omega | (exfalso; tauto)

private theorem largeCount_le_two_of_coll2 (hR0 : ¬ R0 θ α β)
    (h0 : x 0 + x 1 ≠ x 2 + x 3) (h1 : x 0 + x 2 ≠ x 1 + x 3)
    (h2 : x 0 + x 3 = x 1 + x 2) :
    largeCount x α β θ ≤ 2 := by
  classical
  have hnot0 := not_large_coll_and_noncoll hR0 h2 h0
  have hnot1 := not_large_coll_and_noncoll hR0 h2 h1
  unfold largeCount
  split_ifs with g0 g1 g2 <;> first | omega | (exfalso; tauto)

/-- 3-double domain: large count is `0` or `3`. -/
private theorem largeCount_eq_zero_or_three_of_all_coll
    (h0 : x 0 + x 1 = x 2 + x 3) (h1 : x 0 + x 2 = x 1 + x 3)
    (h2 : x 0 + x 3 = x 1 + x 2) :
    largeCount x α β θ = 0 ∨ largeCount x α β θ = 3 := by
  classical
  by_cases hrrβ : rr θ.1 θ.2 β = 0
  · right
    unfold largeCount
    rw [if_pos ((large_iff_of_coll h0).mpr hrrβ),
      if_pos ((large_iff_of_coll h1).mpr hrrβ),
      if_pos ((large_iff_of_coll h2).mpr hrrβ)]
  · left
    unfold largeCount
    rw [if_neg (fun h => hrrβ ((large_iff_of_coll h0).mp h)),
      if_neg (fun h => hrrβ ((large_iff_of_coll h1).mp h)),
      if_neg (fun h => hrrβ ((large_iff_of_coll h2).mp h))]

private theorem pE_of_coll {m n r s : Fin 4} (hcol : x m + x n = x r + x s) :
    pE x α β m n r s = β := by
  unfold pE pDA pDB
  rw [if_pos hcol, if_pos hcol]
  simp

/-- 3-double domain with `A_β, B_β ≠ 0`: no bad partitions. -/
private theorem badCount_eq_zero_of_all_coll
    (h0 : x 0 + x 1 = x 2 + x 3) (h1 : x 0 + x 2 = x 1 + x 3)
    (h2 : x 0 + x 3 = x 1 + x 2)
    (hA : Ac θ β ≠ 0) (hB : Bc θ β ≠ 0) :
    badCount x α β θ = 0 := by
  classical
  unfold badCount
  rw [pE_of_coll h0, pE_of_coll h1, pE_of_coll h2]
  split_ifs with g0 g1 g2 <;> first | rfl | (exfalso; tauto)

private theorem coll_of_coll_coll' (hx : Function.Injective x)
    (h0 : x 0 + x 1 = x 2 + x 3) (h2 : x 0 + x 3 = x 1 + x 2) :
    x 0 + x 2 = x 1 + x 3 := by
  have h2' : (2 : F) = 0 := by
    have hmul : (2 : F) * (x 1 - x 3) = 0 := by
      linear_combination h0 - h2
    exact (mul_eq_zero.mp hmul).resolve_right
      (sub_ne_zero.mpr (hx.ne (by decide)))
  linear_combination h0 + (x 2 - x 1) * h2'

private theorem coll_of_coll_coll'' (hx : Function.Injective x)
    (h1 : x 0 + x 2 = x 1 + x 3) (h2 : x 0 + x 3 = x 1 + x 2) :
    x 0 + x 1 = x 2 + x 3 := by
  have h2' : (2 : F) = 0 := by
    have hmul : (2 : F) * (x 2 - x 3) = 0 := by
      linear_combination h1 - h2
    exact (mul_eq_zero.mp hmul).resolve_right
      (sub_ne_zero.mpr (hx.ne (by decide)))
  linear_combination h1 + (x 1 - x 2) * h2'

private theorem perThetaArith1' (q d c r b L bad extra loss ab0 : ℤ) (hq : 4 ≤ q)
    (hd : d = 0 ∨ d = 1 ∨ d = 2) (hc : c = 0 ∨ c = 1 ∨ c = 2) (hcd : c ≤ d)
    (hr : r = 0 ∨ r = 1) (hdcr : d ≤ c + r)
    (hb : b = 0 ∨ b = 1 ∨ b = 2)
    (hL0 : 0 ≤ L) (hL3 : L ≤ 3) (hLr : L ≤ 3 * (1 - r)) (hbad0 : 0 ≤ bad) (hbadL : bad ≤ L)
    (hextra0 : 0 ≤ extra) (hextraL : extra ≤ L)
    (hextra1 : extra ≤ d * L) (hextra2 : extra ≤ (b - 1) ^ 2 * L)
    (hq4d0 : b ≤ 1 + (q - 4) + d)
    (hq4d1a : b ≤ 1 + (q - 4) + c + (1 - r) + (d - 1) ^ 2)
    (hq4d1b : b ≤ 1 + (q - 4) + (3 - L) + (d - 1) ^ 2)
    (hqLcases : (L = 0 ∧ q * L = 0) ∨ (L = 1 ∧ q * L = q) ∨ (L = 2 ∧ q * L = 2 * q) ∨ (L = 3 ∧ q * L = 3 * q))
    (hqbadcases : (bad = 0 ∧ q * bad = 0) ∨ (bad = 1 ∧ q * bad = q) ∨ (bad = 2 ∧ q * bad = 2 * q) ∨ (bad = 3 ∧ q * bad = 3 * q))
    (hqextracases : (extra = 0 ∧ q * extra = 0) ∨ (extra = 1 ∧ q * extra = q) ∨ (extra = 2 ∧ q * extra = 2 * q) ∨ (extra = 3 ∧ q * extra = 3 * q))
    (hqextra_d : q * extra ≤ d * (q * L))
    (hqextra_b : q * extra ≤ (b - 1) ^ 2 * (q * L))
    (hcase : L = 2 ∧ loss = max 0 (9 - q)) :
    6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r) -
      (3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
        bad * ((2 * q - 2) - b * (q - 1)) + extra * q) -
      2 * ((2 * c + r) * b * (q - 1)) - 2 * b ≥
      6 * q ^ 2 - 17 * q + 11 - loss := by
  have hq2 : 4 * q ≤ q ^ 2 := by nlinarith [hq]
  have hq2b : 9 * q - 20 ≤ q ^ 2 := by
    rcases eq_or_lt_of_le hq with rfl | hq5
    · norm_num
    · nlinarith [hq5, sq_nonneg (q - 5)]
  have hbadq : bad * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hbadL (by omega)
  have hextraq : extra * q ≤ L * q :=
    mul_le_mul_of_nonneg_right hextraL (by omega)
  have hLq : L * q ≤ 3 * q :=
    mul_le_mul_of_nonneg_right hL3 (by omega)
  have hqbad : q * bad ≤ q * L :=
    mul_le_mul_of_nonneg_left hbadL (by omega)
  have hqextra : q * extra ≤ q * L :=
    mul_le_mul_of_nonneg_left hextraL (by omega)
  have hqL : q * L ≤ 3 * q := by
    have h := mul_le_mul_of_nonneg_left hL3 (by omega : (0:ℤ) ≤ q)
    linarith
  have hcommL : q * L = L * q := by ring
  have hcommbad : q * bad = bad * q := by ring
  have hcommextra : q * extra = extra * q := by ring
  have hqLnn : 0 ≤ q * L := mul_nonneg (by omega) hL0
  have hqbadnn : 0 ≤ q * bad := mul_nonneg (by omega) hbad0
  have hqextrann : 0 ≤ q * extra := mul_nonneg (by omega) hextra0
  rcases hd with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hcase with ⟨rfl, rfl⟩ <;>
    (try simp only [max_def]) <;> (try split_ifs) <;> ring_nf <;> omega


/-- Per-`θ` loss relative to `T = 6q² - 17q + 11` in the
non-R0, non-Emp case (Classes B/C). -/
private def perThetaLoss (x α β : Fin 4 → F) (θ : F × F) : ℤ :=
  if ndt0 x α β = 0 ∧ x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
      x 0 + x 3 = x 1 + x 2 ∧ largeCount x α β θ = 3 ∧
      Fintype.card F ≠ 4 then
    (Fintype.card F : ℤ) + 3
  else if ndt0 x α β = 0 ∧ x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
      x 0 + x 3 = x 1 + x 2 ∧ largeCount x α β θ = 3 ∧
      Fintype.card F = 4 ∧ (Ac θ β = 0 ∨ Bc θ β = 0) then
    5
  else if ((x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧
        x 0 + x 3 ≠ x 1 + x 2) ∨
      (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
        x 0 + x 3 ≠ x 1 + x 2) ∨
      (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧
        x 0 + x 3 = x 1 + x 2)) ∧ largeCount x α β θ = 2 then
    max 0 (9 - (Fintype.card F : ℤ))
  else
    0

/-- Domain-case arithmetic for `per_theta_ge`. -/
private theorem per_theta_harith (hx : Function.Injective x)
    (hR0 : ¬ R0 θ α β)
    {q d c r b L bad extra loss ab0 : ℤ}
    (hqdef : q = (Fintype.card F : ℤ))
    (hddef : d = (ndt0 x α β : ℤ)) (hLdef : L = (largeCount x α β θ : ℤ))
    (hbaddef : bad = (badCount x α β θ : ℤ))
    (hlossdef : loss = perThetaLoss x α β θ)
    (hab0def : ab0 = if Ac θ β = 0 ∨ Bc θ β = 0 then 1 else 0)
    (hq' : 4 ≤ q) (hd : d = 0 ∨ d = 1 ∨ d = 2)
    (hc : c = 0 ∨ c = 1 ∨ c = 2) (hcd : c ≤ d)
    (hr : r = 0 ∨ r = 1) (hdcr : d ≤ c + r)
    (hb : b = 0 ∨ b = 1 ∨ b = 2) (hL0 : 0 ≤ L) (hL3 : L ≤ 3)
    (hLr : L ≤ 3 * (1 - r)) (hbad0 : 0 ≤ bad) (hbadL : bad ≤ L)
    (hextra0 : 0 ≤ extra) (hextraL : extra ≤ L)
    (hextra1 : extra ≤ d * L) (hextra2 : extra ≤ (b - 1) ^ 2 * L)
    (hq4d0 : b ≤ 1 + (q - 4) + d)
    (hq4d1a : b ≤ 1 + (q - 4) + c + (1 - r) + (d - 1) ^ 2)
    (hq4d1b : b ≤ 1 + (q - 4) + (3 - L) + (d - 1) ^ 2)
    (hqLcases : (L = 0 ∧ q * L = 0) ∨ (L = 1 ∧ q * L = q) ∨
      (L = 2 ∧ q * L = 2 * q) ∨ (L = 3 ∧ q * L = 3 * q))
    (hqbadcases : (bad = 0 ∧ q * bad = 0) ∨ (bad = 1 ∧ q * bad = q) ∨
      (bad = 2 ∧ q * bad = 2 * q) ∨ (bad = 3 ∧ q * bad = 3 * q))
    (hqextracases : (extra = 0 ∧ q * extra = 0) ∨
      (extra = 1 ∧ q * extra = q) ∨ (extra = 2 ∧ q * extra = 2 * q) ∨
      (extra = 3 ∧ q * extra = 3 * q))
    (hqextra_d : q * extra ≤ d * (q * L))
    (hqextra_b : q * extra ≤ (b - 1) ^ 2 * (q * L)) :
    6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r) -
        (3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
          bad * ((2 * q - 2) - b * (q - 1)) + extra * q) -
        2 * ((2 * c + r) * b * (q - 1)) - 2 * b ≥
        6 * q ^ 2 - 17 * q + 11 - loss := by

    by_cases h0 : x 0 + x 1 = x 2 + x 3
    · by_cases h1 : x 0 + x 2 = x 1 + x 3
      · -- all collision
        have h2 : x 0 + x 3 = x 1 + x 2 := coll_of_coll_coll hx h0 h1
        rcases largeCount_eq_zero_or_three_of_all_coll h0 h1 h2 with hLval | hLval
        · have hloss : loss = 0 := by
            rw [hlossdef]
            unfold perThetaLoss
            rw [if_neg (by rintro ⟨-,-,-,-,hL3',-⟩; rw [hLval] at hL3'; norm_num at hL3' : ¬ (ndt0 x α β = 0 ∧ x 0 + x 1 = x 2 + x 3 ∧
              x 0 + x 2 = x 1 + x 3 ∧ x 0 + x 3 = x 1 + x 2 ∧
              largeCount x α β θ = 3 ∧ Fintype.card F ≠ 4)),
              if_neg (by rintro ⟨-,-,-,-,hL3',-,-⟩; rw [hLval] at hL3'; norm_num at hL3' : ¬ (ndt0 x α β = 0 ∧ x 0 + x 1 = x 2 + x 3 ∧
              x 0 + x 2 = x 1 + x 3 ∧ x 0 + x 3 = x 1 + x 2 ∧
              largeCount x α β θ = 3 ∧ Fintype.card F = 4 ∧
              (Ac θ β = 0 ∨ Bc θ β = 0))),
              if_neg (by
                rintro ⟨hone, -⟩
                rcases hone with ⟨-, h1', -⟩ | ⟨h0', -, -⟩ | ⟨h0', -, -⟩
                · exact h1' h1
                · exact h0' h0
                · exact h0' h0)]
          have hLval' : L = 0 := by rw [hLdef, hLval]; simp
          exact perThetaArith2 q d c r b L bad extra loss ab0 hq' hd hc hcd hr
            hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL hextra1 hextra2
            hq4d0 hq4d1a hq4d1b hqLcases hqbadcases hqextracases hqextra_d
            hqextra_b ⟨hloss, hLval'⟩
        · have hLval' : L = 3 := by rw [hLdef, hLval]; simp
          by_cases hd0 : ndt0 x α β = 0
          · by_cases hqq : Fintype.card F = 4
            · by_cases hab : Ac θ β = 0 ∨ Bc θ β = 0
              · have hloss : loss = 5 := by
                  rw [hlossdef]
                  unfold perThetaLoss
                  rw [if_neg (by simp_all : ¬ (ndt0 x α β = 0 ∧
                    x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
                    x 0 + x 3 = x 1 + x 2 ∧ largeCount x α β θ = 3 ∧
                    Fintype.card F ≠ 4)),
                    if_pos ⟨hd0, h0, h1, h2, hLval, hqq, hab⟩]
                have hd0' : d = 0 := by rw [hddef, hd0]; simp
                have hqq' : q = 4 := by
                  rw [hqdef]; exact_mod_cast hqq
                have hab0' : ab0 = 1 := by rw [hab0def, if_pos hab]
                exact perThetaArith5 q d c r b L bad extra loss ab0 hq' hd hc
                  hcd hr hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL
                  hextra1 hextra2 hq4d0 hq4d1a hq4d1b hqLcases hqbadcases
                  hqextracases hqextra_d hqextra_b
                  ⟨hd0', hLval', hqq', hab0', hloss⟩
              · have hloss : loss = 0 := by
                  rw [hlossdef]
                  unfold perThetaLoss
                  rw [if_neg (by simp_all : ¬ (ndt0 x α β = 0 ∧
                    x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
                    x 0 + x 3 = x 1 + x 2 ∧ largeCount x α β θ = 3 ∧
                    Fintype.card F ≠ 4)),
                    if_neg (by
                      rintro ⟨-, -, -, -, -, -, hab'⟩
                      exact hab hab'),
                    if_neg (by
                      rintro ⟨hone, -⟩
                      rcases hone with ⟨-, h1', -⟩ | ⟨h0', -, -⟩ | ⟨h0', -, -⟩
                      · exact h1' h1
                      · exact h0' h0
                      · exact h0' h0)]
                have hd0' : d = 0 := by rw [hddef, hd0]; simp
                have hqq' : q = 4 := by
                  rw [hqdef]; exact_mod_cast hqq
                have hab0' : ab0 = 0 := by rw [hab0def, if_neg hab]
                have hbadval : bad = 0 := by
                  have hA : Ac θ β ≠ 0 := fun h => hab (Or.inl h)
                  have hB : Bc θ β ≠ 0 := fun h => hab (Or.inr h)
                  have := badCount_eq_zero_of_all_coll (α := α) h0 h1 h2 hA hB
                  rw [hbaddef, this]; simp
                exact perThetaArith6 q d c r b L bad extra loss ab0 hq' hd hc
                  hcd hr hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL
                  hextra1 hextra2 hq4d0 hq4d1a hq4d1b hqLcases hqbadcases
                  hqextracases hqextra_d hqextra_b
                  ⟨hd0', hLval', hqq', hab0', hbadval, hloss⟩
            · have hloss : loss = q + 3 := by
                rw [hlossdef]
                unfold perThetaLoss
                rw [if_pos ⟨hd0, h0, h1, h2, hLval, hqq⟩, hqdef]
              have hd0' : d = 0 := by rw [hddef, hd0]; simp
              have hqq' : q ≠ 4 := by
                rw [hqdef]
                intro h
                apply hqq
                exact_mod_cast h
              exact perThetaArith4 q d c r b L bad extra loss ab0 hq' hd hc
                hcd hr hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL
                hextra1 hextra2 hq4d0 hq4d1a hq4d1b hqLcases hqbadcases
                hqextracases hqextra_d hqextra_b ⟨hd0', hLval', hqq', hloss⟩
          · have hloss : loss = 0 := by
              rw [hlossdef]
              unfold perThetaLoss
              rw [if_neg (by
                rintro ⟨hd0', -⟩
                exact hd0 hd0'),
                if_neg (by
                rintro ⟨hd0', -⟩
                exact hd0 hd0'),
                if_neg (by
                  rintro ⟨hone, -⟩
                  rcases hone with ⟨-, h1', -⟩ | ⟨h0', -, -⟩ | ⟨h0', -, -⟩
                  · exact h1' h1
                  · exact h0' h0
                  · exact h0' h0)]
            have hd0' : d ≠ 0 := by
              rw [hddef]
              intro h
              apply hd0
              exact_mod_cast h
            exact perThetaArith3 q d c r b L bad extra loss ab0 hq' hd hc
              hcd hr hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL
              hextra1 hextra2 hq4d0 hq4d1a hq4d1b hqLcases hqbadcases
              hqextracases hqextra_d hqextra_b ⟨hloss, hLval', hd0'⟩
      · by_cases h2 : x 0 + x 3 = x 1 + x 2
        · -- coll0, coll2 => all collision (contradicts h1)
          exact absurd (coll_of_coll_coll' hx h0 h2) h1
        · -- exactly one: coll0
          have hLle := largeCount_le_two_of_coll0 hR0 h0 h1 h2
          by_cases hLval : largeCount x α β θ = 2
          · have hloss : loss = max 0 (9 - q) := by
              rw [hlossdef]
              unfold perThetaLoss
              rw [if_neg (by
                rintro ⟨-, -, h1', -⟩
                exact h1 h1'),
                if_neg (by
                rintro ⟨-, -, h1', -⟩
                exact h1 h1'),
                if_pos ⟨Or.inl ⟨h0, h1, h2⟩, hLval⟩]
              rw [hqdef]
            have hLval' : L = 2 := by rw [hLdef, hLval]; simp
            exact perThetaArith1' q d c r b L bad extra loss ab0 hq' hd hc
              hcd hr hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL
              hextra1 hextra2 hq4d0 hq4d1a hq4d1b hqLcases hqbadcases
              hqextracases hqextra_d hqextra_b ⟨hLval', hloss⟩
          · have hloss : loss = 0 := by
              rw [hlossdef]
              unfold perThetaLoss
              rw [if_neg (by
                rintro ⟨-, -, h1', -⟩
                exact h1 h1'),
                if_neg (by
                rintro ⟨-, -, h1', -⟩
                exact h1 h1'),
                if_neg (by
                  rintro ⟨-, hLval'⟩
                  exact hLval hLval')]
            have hLle' : L ≤ 1 := by
              rw [hLdef]
              have : largeCount x α β θ ≤ 1 := by omega
              exact_mod_cast this
            exact perThetaArith0 q d c r b L bad extra loss ab0 hq' hd hc
              hcd hr hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL
              hextra1 hextra2 hq4d0 hq4d1a hq4d1b hqLcases hqbadcases
              hqextracases hqextra_d hqextra_b ⟨hloss, hLle'⟩
    · by_cases h1 : x 0 + x 2 = x 1 + x 3
      · by_cases h2 : x 0 + x 3 = x 1 + x 2
        · exact absurd (coll_of_coll_coll'' hx h1 h2) h0
        · -- exactly one: coll1
          have hLle := largeCount_le_two_of_coll1 hR0 h0 h1 h2
          by_cases hLval : largeCount x α β θ = 2
          · have hloss : loss = max 0 (9 - q) := by
              rw [hlossdef]
              unfold perThetaLoss
              rw [if_neg (by
                rintro ⟨-, h0', -⟩
                exact h0 h0'),
                if_neg (by
                rintro ⟨-, h0', -⟩
                exact h0 h0'),
                if_pos ⟨Or.inr (Or.inl ⟨h0, h1, h2⟩), hLval⟩]
              rw [hqdef]
            have hLval' : L = 2 := by rw [hLdef, hLval]; simp
            exact perThetaArith1' q d c r b L bad extra loss ab0 hq' hd hc
              hcd hr hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL
              hextra1 hextra2 hq4d0 hq4d1a hq4d1b hqLcases hqbadcases
              hqextracases hqextra_d hqextra_b ⟨hLval', hloss⟩
          · have hloss : loss = 0 := by
              rw [hlossdef]
              unfold perThetaLoss
              rw [if_neg (by
                rintro ⟨-, h0', -⟩
                exact h0 h0'),
                if_neg (by
                rintro ⟨-, h0', -⟩
                exact h0 h0'),
                if_neg (by
                  rintro ⟨-, hLval'⟩
                  exact hLval hLval')]
            have hLle' : L ≤ 1 := by
              rw [hLdef]
              have : largeCount x α β θ ≤ 1 := by omega
              exact_mod_cast this
            exact perThetaArith0 q d c r b L bad extra loss ab0 hq' hd hc
              hcd hr hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL
              hextra1 hextra2 hq4d0 hq4d1a hq4d1b hqLcases hqbadcases
              hqextracases hqextra_d hqextra_b ⟨hloss, hLle'⟩
      · by_cases h2 : x 0 + x 3 = x 1 + x 2
        · -- exactly one: coll2
          have hLle := largeCount_le_two_of_coll2 hR0 h0 h1 h2
          by_cases hLval : largeCount x α β θ = 2
          · have hloss : loss = max 0 (9 - q) := by
              rw [hlossdef]
              unfold perThetaLoss
              rw [if_neg (by
                rintro ⟨-, h0', -⟩
                exact h0 h0'),
                if_neg (by
                rintro ⟨-, h0', -⟩
                exact h0 h0'),
                if_pos ⟨Or.inr (Or.inr ⟨h0, h1, h2⟩), hLval⟩]
              rw [hqdef]
            have hLval' : L = 2 := by rw [hLdef, hLval]; simp
            exact perThetaArith1' q d c r b L bad extra loss ab0 hq' hd hc
              hcd hr hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL
              hextra1 hextra2 hq4d0 hq4d1a hq4d1b hqLcases hqbadcases
              hqextracases hqextra_d hqextra_b ⟨hLval', hloss⟩
          · have hloss : loss = 0 := by
              rw [hlossdef]
              unfold perThetaLoss
              rw [if_neg (by
                rintro ⟨-, h0', -⟩
                exact h0 h0'),
                if_neg (by
                rintro ⟨-, h0', -⟩
                exact h0 h0'),
                if_neg (by
                  rintro ⟨-, hLval'⟩
                  exact hLval hLval')]
            have hLle' : L ≤ 1 := by
              rw [hLdef]
              have : largeCount x α β θ ≤ 1 := by omega
              exact_mod_cast this
            exact perThetaArith0 q d c r b L bad extra loss ab0 hq' hd hc
              hcd hr hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL
              hextra1 hextra2 hq4d0 hq4d1a hq4d1b hqLcases hqbadcases
              hqextracases hqextra_d hqextra_b ⟨hloss, hLle'⟩
        · -- no collision
          have hLle := largeCount_le_one_of_no_coll hx hR0 h0 h1 h2
          have hloss : loss = 0 := by
            rw [hlossdef]
            unfold perThetaLoss
            rw [if_neg (by
              rintro ⟨-, h0', -⟩
              exact h0 h0'),
              if_neg (by
              rintro ⟨-, h0', -⟩
              exact h0 h0'),
              if_neg (by
                rintro ⟨hone, -⟩
                rcases hone with ⟨h0', -, -⟩ | ⟨-, h1', -⟩ | ⟨-, -, h2'⟩
                · exact h0 h0'
                · exact h1 h1'
                · exact h2 h2')]
          have hLle' : L ≤ 1 := by
            rw [hLdef]
            exact_mod_cast hLle
          exact perThetaArith0 q d c r b L bad extra loss ab0 hq' hd hc
            hcd hr hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL
            hextra1 hextra2 hq4d0 hq4d1a hq4d1b hqLcases hqbadcases
            hqextracases hqextra_d hqextra_b ⟨hloss, hLle'⟩

/-- Combine S1/Isum/N3 bounds with per-`θ` arithmetic. -/
private theorem combine_bounds {S1 IsumV N3 U q c r b L bad extra loss : ℤ}
    (hU : U = S1 - IsumV - 2 * N3 - 2 * b)
    (hS1 : S1 ≥ 6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r))
    (hIsum : IsumV ≤ 3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
      bad * ((2 * q - 2) - b * (q - 1)) + extra * q)
    (hN3 : N3 ≤ (2 * c + r) * b * (q - 1))
    (harith : 6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r) -
        (3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
          bad * ((2 * q - 2) - b * (q - 1)) + extra * q) -
        2 * ((2 * c + r) * b * (q - 1)) - 2 * b ≥
        6 * q ^ 2 - 17 * q + 11 - loss) :
    U ≥ 6 * q ^ 2 - 17 * q + 11 - loss := by
  linarith only [hU, hS1, hIsum, hN3, harith]

/-- `q = 4` repair inequality, Class C case. -/
private theorem repair_ineq0 (hq : 4 ≤ Fintype.card F) {q d b : ℤ}
    (hqdef : q = (Fintype.card F : ℤ)) (hddef : d = (ndt0 x α β : ℤ))
    (hbdef : b = (#(BLs θ α β) : ℤ)) (hb2 : #(BLs θ α β) ≤ 2)
    (hq4C : Fintype.card F = 4 → ndt0 x α β = 0 → #(BLs θ α β) ≤ 1) :
    b ≤ 1 + (q - 4) + d := by

    by_cases hqq : Fintype.card F = 4
    · by_cases hd0 : ndt0 x α β = 0
      · have hb1 := hq4C hqq hd0
        rw [hqdef, hddef, hbdef]
        have h1 : ((Fintype.card F : ℤ)) = 4 := by exact_mod_cast hqq
        have h2 : ((ndt0 x α β : ℤ)) = 0 := by exact_mod_cast hd0
        have h3 : ((#(BLs θ α β) : ℤ)) ≤ 1 := by exact_mod_cast hb1
        omega
      · rw [hqdef, hddef, hbdef]
        have h1 : ((Fintype.card F : ℤ)) = 4 := by exact_mod_cast hqq
        have h2 : (1 : ℤ) ≤ ndt0 x α β := by
          have : 1 ≤ ndt0 x α β := by omega
          exact_mod_cast this
        have h3 : ((#(BLs θ α β) : ℤ)) ≤ 2 := by exact_mod_cast hb2
        omega
    · rw [hqdef, hddef, hbdef]
      have h1 : (5 : ℤ) ≤ Fintype.card F := by
        have : 5 ≤ Fintype.card F := by omega
        exact_mod_cast this
      have h2 : (0 : ℤ) ≤ ndt0 x α β := by positivity
      have h3 : ((#(BLs θ α β) : ℤ)) ≤ 2 := by exact_mod_cast hb2
      omega

/-- `q = 4` repair inequality, Class B Emp/R0 case. -/
private theorem repair_ineq1a (hq : 4 ≤ Fintype.card F)
    (hndt : ndt0 x α β ≤ 2) {q d c r b : ℤ}
    (hqdef : q = (Fintype.card F : ℤ)) (hddef : d = (ndt0 x α β : ℤ))
    (hcdef : c = (ncross x α β θ : ℤ)) (hrdef : r = (nrr0 x α β θ : ℤ))
    (hbdef : b = (#(BLs θ α β) : ℤ)) (hb2 : #(BLs θ α β) ≤ 2)
    (hr1 : nrr0 x α β θ ≤ 1)
    (hq4B1 : Fintype.card F = 4 → ndt0 x α β = 1 → ncross x α β θ = 0 →
      nrr0 x α β θ = 1 → #(BLs θ α β) ≤ 1) :
    b ≤ 1 + (q - 4) + c + (1 - r) + (d - 1) ^ 2 := by

    by_cases hqq : Fintype.card F = 4
    · by_cases hd1 : ndt0 x α β = 1
      · by_cases hc0 : ncross x α β θ = 0
        · by_cases hr1' : nrr0 x α β θ = 1
          · have hb1 := hq4B1 hqq hd1 hc0 hr1'
            rw [hqdef, hddef, hcdef, hrdef, hbdef]
            have h1 : ((Fintype.card F : ℤ)) = 4 := by exact_mod_cast hqq
            have h2 : ((ndt0 x α β : ℤ)) = 1 := by exact_mod_cast hd1
            have h3 : ((ncross x α β θ : ℤ)) = 0 := by exact_mod_cast hc0
            have h4 : ((nrr0 x α β θ : ℤ)) = 1 := by exact_mod_cast hr1'
            have h5 : ((#(BLs θ α β) : ℤ)) ≤ 1 := by exact_mod_cast hb1
            have hsq : (0 : ℤ) ≤ ((ndt0 x α β : ℤ) - 1) ^ 2 := by positivity
            omega
          · rw [hqdef, hddef, hcdef, hrdef, hbdef]
            have h1 : ((Fintype.card F : ℤ)) = 4 := by exact_mod_cast hqq
            have h2 : ((ndt0 x α β : ℤ)) = 1 := by exact_mod_cast hd1
            have h3 : (0 : ℤ) ≤ ncross x α β θ := by positivity
            have h4 : ((nrr0 x α β θ : ℤ)) ≤ 0 := by
              have : nrr0 x α β θ = 0 := by omega
              rw [this]; simp
            have h5 : ((#(BLs θ α β) : ℤ)) ≤ 2 := by exact_mod_cast hb2
            have hsq : (0 : ℤ) ≤ ((ndt0 x α β : ℤ) - 1) ^ 2 := by positivity
            omega
        · rw [hqdef, hddef, hcdef, hrdef, hbdef]
          have h1 : ((Fintype.card F : ℤ)) = 4 := by exact_mod_cast hqq
          have h2 : ((ndt0 x α β : ℤ)) = 1 := by exact_mod_cast hd1
          have h3 : (1 : ℤ) ≤ ncross x α β θ := by
            have : 1 ≤ ncross x α β θ := by omega
            exact_mod_cast this
          have h4 : ((nrr0 x α β θ : ℤ)) ≤ 1 := by exact_mod_cast hr1
          have h5 : ((#(BLs θ α β) : ℤ)) ≤ 2 := by exact_mod_cast hb2
          have hsq : (0 : ℤ) ≤ ((ndt0 x α β : ℤ) - 1) ^ 2 := by positivity
          omega
      · rw [hqdef, hddef, hcdef, hrdef, hbdef]
        have h1 : ((Fintype.card F : ℤ)) = 4 := by exact_mod_cast hqq
        have h2 : ((ndt0 x α β : ℤ)) = 0 ∨ ((ndt0 x α β : ℤ)) = 2 := by
          have : ndt0 x α β = 0 ∨ ndt0 x α β = 2 := by omega
          rcases this with h | h
          · left; exact_mod_cast h
          · right; exact_mod_cast h
        have h3 : (0 : ℤ) ≤ ncross x α β θ := by positivity
        have h4 : ((nrr0 x α β θ : ℤ)) ≤ 1 := by exact_mod_cast hr1
        have h5 : ((#(BLs θ α β) : ℤ)) ≤ 2 := by exact_mod_cast hb2
        have hsq : ((ndt0 x α β : ℤ) - 1) ^ 2 = 1 := by
          rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
        omega
    · rw [hqdef, hddef, hcdef, hrdef, hbdef]
      have h1 : (5 : ℤ) ≤ Fintype.card F := by
        have : 5 ≤ Fintype.card F := by omega
        exact_mod_cast this
      have h3 : (0 : ℤ) ≤ ncross x α β θ := by positivity
      have h4 : ((nrr0 x α β θ : ℤ)) ≤ 1 := by exact_mod_cast hr1
      have h5 : ((#(BLs θ α β) : ℤ)) ≤ 2 := by exact_mod_cast hb2
      have h6 : (0 : ℤ) ≤ ((ndt0 x α β : ℤ) - 1) ^ 2 := by positivity
      have hsq : (0 : ℤ) ≤ ((ndt0 x α β : ℤ) - 1) ^ 2 := by positivity
      omega

/-- `q = 4` repair inequality, Class B 3-double case. -/
private theorem repair_ineq1b (hx : Function.Injective x)
    (hq : 4 ≤ Fintype.card F) (hndt : ndt0 x α β ≤ 2)
    (hR0 : ¬ R0 θ α β) {q d b L : ℤ}
    (hqdef : q = (Fintype.card F : ℤ)) (hddef : d = (ndt0 x α β : ℤ))
    (hbdef : b = (#(BLs θ α β) : ℤ)) (hLdef : L = (largeCount x α β θ : ℤ))
    (hb2 : #(BLs θ α β) ≤ 2)
    (hq4B2 : Fintype.card F = 4 → ndt0 x α β = 1 →
      x 0 + x 1 = x 2 + x 3 → x 0 + x 2 = x 1 + x 3 →
      x 0 + x 3 = x 1 + x 2 → rr θ.1 θ.2 β = 0 → #(BLs θ α β) ≤ 1) :
    b ≤ 1 + (q - 4) + (3 - L) + (d - 1) ^ 2 := by

    by_cases hqq : Fintype.card F = 4
    · by_cases hd1 : ndt0 x α β = 1
      · by_cases hL3' : largeCount x α β θ = 3
        · -- L = 3 forces all-collision and rr β = 0
          have hall : x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
              x 0 + x 3 = x 1 + x 2 := by
            by_cases h0 : x 0 + x 1 = x 2 + x 3
            · by_cases h1 : x 0 + x 2 = x 1 + x 3
              · exact ⟨h0, h1, coll_of_coll_coll hx h0 h1⟩
              · by_cases h2 : x 0 + x 3 = x 1 + x 2
                · exact ⟨h0, coll_of_coll_coll' hx h0 h2, h2⟩
                · have := largeCount_le_two_of_coll0 hR0 h0 h1 h2
                  omega
            · by_cases h1 : x 0 + x 2 = x 1 + x 3
              · by_cases h2 : x 0 + x 3 = x 1 + x 2
                · exact ⟨coll_of_coll_coll'' hx h1 h2, h1, h2⟩
                · have := largeCount_le_two_of_coll1 hR0 h0 h1 h2
                  omega
              · by_cases h2 : x 0 + x 3 = x 1 + x 2
                · have := largeCount_le_two_of_coll2 hR0 h0 h1 h2
                  omega
                · have := largeCount_le_one_of_no_coll hx hR0 h0 h1 h2
                  omega
          have hlarge0 : rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 := by
            by_contra hlarge0
            unfold largeCount at hL3'
            rw [if_neg hlarge0] at hL3'
            split_ifs at hL3' <;> omega
          have hrrβ : rr θ.1 θ.2 β = 0 :=
            (large_iff_of_coll hall.1).mp hlarge0
          have hb1 := hq4B2 hqq hd1 hall.1 hall.2.1 hall.2.2 hrrβ
          rw [hqdef, hddef, hLdef, hbdef]
          have h1 : ((Fintype.card F : ℤ)) = 4 := by exact_mod_cast hqq
          have h2 : ((ndt0 x α β : ℤ)) = 1 := by exact_mod_cast hd1
          have h3 : ((largeCount x α β θ : ℤ)) = 3 := by exact_mod_cast hL3'
          have h5 : ((#(BLs θ α β) : ℤ)) ≤ 1 := by exact_mod_cast hb1
          have hsq : (0 : ℤ) ≤ ((ndt0 x α β : ℤ) - 1) ^ 2 := by positivity
          omega
        · rw [hqdef, hddef, hLdef, hbdef]
          have h1 : ((Fintype.card F : ℤ)) = 4 := by exact_mod_cast hqq
          have h2 : ((ndt0 x α β : ℤ)) = 1 := by exact_mod_cast hd1
          have h3 : ((largeCount x α β θ : ℤ)) ≤ 2 := by
            have : largeCount x α β θ ≤ 2 := by
              have := largeCount_le_three (x := x) (α := α) (β := β) (θ := θ)
              omega
            exact_mod_cast this
          have h5 : ((#(BLs θ α β) : ℤ)) ≤ 2 := by exact_mod_cast hb2
          have hsq : (0 : ℤ) ≤ ((ndt0 x α β : ℤ) - 1) ^ 2 := by positivity
          omega
      · rw [hqdef, hddef, hLdef, hbdef]
        have h1 : ((Fintype.card F : ℤ)) = 4 := by exact_mod_cast hqq
        have h2 : ((ndt0 x α β : ℤ)) = 0 ∨ ((ndt0 x α β : ℤ)) = 2 := by
          have : ndt0 x α β = 0 ∨ ndt0 x α β = 2 := by omega
          rcases this with h | h
          · left; exact_mod_cast h
          · right; exact_mod_cast h
        have h3 : ((largeCount x α β θ : ℤ)) ≤ 3 := by
          exact_mod_cast largeCount_le_three
        have h5 : ((#(BLs θ α β) : ℤ)) ≤ 2 := by exact_mod_cast hb2
        have hsq : ((ndt0 x α β : ℤ) - 1) ^ 2 = 1 := by
          rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
        omega
    · rw [hqdef, hddef, hLdef, hbdef]
      have h1 : (5 : ℤ) ≤ Fintype.card F := by
        have : 5 ≤ Fintype.card F := by omega
        exact_mod_cast this
      have h3 : ((largeCount x α β θ : ℤ)) ≤ 3 := by
        exact_mod_cast largeCount_le_three
      have h5 : ((#(BLs θ α β) : ℤ)) ≤ 2 := by exact_mod_cast hb2
      have h6 : (0 : ℤ) ≤ ((ndt0 x α β : ℤ) - 1) ^ 2 := by positivity
      have hsq : (0 : ℤ) ≤ ((ndt0 x α β : ℤ) - 1) ^ 2 := by positivity
      omega

/-- Per-`θ` arithmetic bound with explicit integer parameters. -/
private theorem per_theta_params (hx : Function.Injective x) (hInd : Ind α β)
    (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F)
    (hR0 : ¬ R0 θ α β) (hb2 : #(BLs θ α β) ≤ 2)
    (hq4C : Fintype.card F = 4 → ndt0 x α β = 0 → #(BLs θ α β) ≤ 1)
    (hq4B1 : Fintype.card F = 4 → ndt0 x α β = 1 → ncross x α β θ = 0 →
      nrr0 x α β θ = 1 → #(BLs θ α β) ≤ 1)
    (hq4B2 : Fintype.card F = 4 → ndt0 x α β = 1 →
      x 0 + x 1 = x 2 + x 3 → x 0 + x 2 = x 1 + x 3 →
      x 0 + x 3 = x 1 + x 2 → rr θ.1 θ.2 β = 0 → #(BLs θ α β) ≤ 1) :
    6 * ((Fintype.card F : ℤ) - 1) ^ 2 +
        3 * ((Fintype.card F : ℤ) - 1) *
          ((Fintype.card F : ℤ) * ncross x α β θ + nrr0 x α β θ) -
        (3 * ((#(BLs θ α β) : ℤ) + 2) +
          largeCount x α β θ *
            ((#(BLs θ α β) : ℤ) * ((Fintype.card F : ℤ) - 1) -
              ((#(BLs θ α β) : ℤ) + 2)) +
          badCount x α β θ *
            ((2 * (Fintype.card F : ℤ) - 2) -
              (#(BLs θ α β) : ℤ) * ((Fintype.card F : ℤ) - 1)) +
          extraCount x α β θ * (Fintype.card F : ℤ)) -
        2 * ((2 * (ncross x α β θ : ℤ) + nrr0 x α β θ) *
          (#(BLs θ α β) : ℤ) * ((Fintype.card F : ℤ) - 1)) -
        2 * (#(BLs θ α β) : ℤ) ≥
        6 * (Fintype.card F : ℤ) ^ 2 - 17 * (Fintype.card F : ℤ) + 11 -
          perThetaLoss x α β θ := by
  classical
  set q : ℤ := (Fintype.card F : ℤ) with hqdef
  set d : ℤ := (ndt0 x α β : ℤ) with hddef
  set c : ℤ := (ncross x α β θ : ℤ) with hcdef
  set r : ℤ := (nrr0 x α β θ : ℤ) with hrdef
  set b : ℤ := (#(BLs θ α β) : ℤ) with hbdef
  set L : ℤ := (largeCount x α β θ : ℤ) with hLdef
  set bad : ℤ := (badCount x α β θ : ℤ) with hbaddef
  set extra : ℤ := (extraCount x α β θ : ℤ) with hextradef
  set loss : ℤ := perThetaLoss x α β θ with hlossdef
  set ab0 : ℤ := if Ac θ β = 0 ∨ Bc θ β = 0 then 1 else 0 with hab0def
  have hq' : 4 ≤ q := by rw [hqdef]; exact_mod_cast hq
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by
    rw [hddef]
    have : ndt0 x α β = 0 ∨ ndt0 x α β = 1 ∨ ndt0 x α β = 2 := by omega
    rcases this with h | h | h <;> simp [h]
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by
    have h1 := ncross_le_ndt0 (x := x) (α := α) (β := β) (θ := θ)
    rw [hcdef]
    have : ncross x α β θ = 0 ∨ ncross x α β θ = 1 ∨
        ncross x α β θ = 2 := by omega
    rcases this with h | h | h <;> simp [h]
  have hcd : c ≤ d := by
    have h1 := ncross_le_ndt0 (x := x) (α := α) (β := β) (θ := θ)
    rw [hcdef, hddef]
    exact_mod_cast h1
  have hr1 : nrr0 x α β θ ≤ 1 := nrr0_le_one hx hR0
  have hr : r = 0 ∨ r = 1 := by
    rw [hrdef]
    have : nrr0 x α β θ = 0 ∨ nrr0 x α β θ = 1 := by omega
    rcases this with h | h <;> simp [h]
  have hdcr : d ≤ c + r := by
    have h1 := ndt0_le_ncross_add_nrr0 (x := x) (α := α) (β := β) (θ := θ)
    rw [hddef, hcdef, hrdef]
    exact_mod_cast h1
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by
    rw [hbdef]
    have : #(BLs θ α β) = 0 ∨ #(BLs θ α β) = 1 ∨ #(BLs θ α β) = 2 := by omega
    rcases this with h | h | h <;> simp [h]
  have hL0 : 0 ≤ L := by rw [hLdef]; positivity
  have hL3 : L ≤ 3 := by
    rw [hLdef]
    exact_mod_cast largeCount_le_three
  have hLr : L ≤ 3 * (1 - r) := by
    by_cases hr0 : nrr0 x α β θ = 0
    · have : r = 0 := by rw [hrdef, hr0]; simp
      omega
    · have hrpos : 0 < nrr0 x α β θ := by omega
      have hL0' := largeCount_eq_zero_of_nrr0_pos hx hR0 hrpos
      have : L = 0 := by rw [hLdef, hL0']; simp
      omega
  have hbad0 : 0 ≤ bad := by rw [hbaddef]; positivity
  have hbadL : bad ≤ L := by
    rw [hbaddef, hLdef]
    exact_mod_cast badCount_le_largeCount
  have hextra0 : 0 ≤ extra := by rw [hextradef]; positivity
  have hextraL : extra ≤ L := by
    rw [hextradef, hLdef]
    exact_mod_cast extraCount_le_largeCount
  have hextra1 : extra ≤ d * L := by
    by_cases hd0 : ndt0 x α β = 0
    · have he0 := extraCount_eq_zero_of_ndt0_eq_zero (θ := θ) hd0
      have hextra0' : extra = 0 := by rw [hextradef, he0]; simp
      have hd0' : d = 0 := by rw [hddef, hd0]; simp
      rw [hextra0', hd0']
      simp [hL0]
    · have hdpos : (1 : ℤ) ≤ d := by
        rw [hddef]
        have : 1 ≤ ndt0 x α β := by omega
        exact_mod_cast this
      have hmul : 0 ≤ (d - 1) * L :=
        mul_nonneg (show (0 : ℤ) ≤ d - 1 by omega) hL0
      have hexpand : (d - 1) * L = d * L - L := by ring
      linarith only [hextraL, hmul, hexpand]
  have hextra2 : extra ≤ (b - 1) ^ 2 * L := by
    by_cases hb1 : #(BLs θ α β) = 1
    · have he0 := extraCount_eq_zero_of_bl_ne_two (x := x) (θ := θ) (by rw [hb1]; norm_num)
      have hextra0' : extra = 0 := by rw [hextradef, he0]; simp
      have hb1' : b = 1 := by rw [hbdef, hb1]; simp
      rw [hextra0', hb1']
      simp [hL0]
    · rcases hb with hbval | hbval | hbval
      · rw [hbval]
        simpa using hextraL
      · exfalso
        apply hb1
        rw [hbdef] at hbval
        exact_mod_cast hbval
      · rw [hbval]
        simpa using hextraL
  have hq4d0 : b ≤ 1 + (q - 4) + d :=
    repair_ineq0 hq hqdef hddef hbdef hb2 hq4C
  have hq4d1a : b ≤ 1 + (q - 4) + c + (1 - r) + (d - 1) ^ 2 :=
    repair_ineq1a hq hndt hqdef hddef hcdef hrdef hbdef hb2 hr1 hq4B1
  have hq4d1b : b ≤ 1 + (q - 4) + (3 - L) + (d - 1) ^ 2 :=
    repair_ineq1b hx hq hndt hR0 hqdef hddef hbdef hLdef hb2 hq4B2
  have hcases_of_le_three : ∀ n : ℕ, n ≤ 3 →
      ((n : ℤ) = 0 ∧ q * n = 0) ∨ ((n : ℤ) = 1 ∧ q * n = q) ∨
      ((n : ℤ) = 2 ∧ q * n = 2 * q) ∨ ((n : ℤ) = 3 ∧ q * n = 3 * q) := by
    intro n hn
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · left; simp
    · right; left; simp
    · right; right; left; simp; ring
    · right; right; right; simp; ring
  have hqLcases := hcases_of_le_three (largeCount x α β θ) largeCount_le_three
  have hqbadcases := hcases_of_le_three (badCount x α β θ)
    (le_trans badCount_le_largeCount largeCount_le_three)
  have hqextracases := hcases_of_le_three (extraCount x α β θ)
    (le_trans extraCount_le_largeCount largeCount_le_three)
  have hqextra_d : q * extra ≤ d * (q * L) := by
    have h := mul_le_mul_of_nonneg_left hextra1 (by omega : (0 : ℤ) ≤ q)
    nlinarith [h]
  have hqextra_b : q * extra ≤ (b - 1) ^ 2 * (q * L) := by
    have h := mul_le_mul_of_nonneg_left hextra2 (by omega : (0 : ℤ) ≤ q)
    nlinarith [h]
  have harith : 6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r) -
        (3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
          bad * ((2 * q - 2) - b * (q - 1)) + extra * q) -
        2 * ((2 * c + r) * b * (q - 1)) - 2 * b ≥
        6 * q ^ 2 - 17 * q + 11 - loss :=
    per_theta_harith hx hR0 hqdef hddef hLdef hbaddef hlossdef hab0def hq' hd hc hcd hr
      hdcr hb hL0 hL3 hLr hbad0 hbadL hextra0 hextraL hextra1 hextra2
      hq4d0 hq4d1a hq4d1b hqLcases hqbadcases hqextracases hqextra_d
      hqextra_b
  exact harith

/-- Per-`θ` bound, non-R0 non-Emp case, modulo the three `q = 4`
base-locus repairs (hypotheses `hq4C`, `hq4B1`, `hq4B2`). -/
private theorem per_theta_ge (hx : Function.Injective x) (hInd : Ind α β)
    (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F)
    (hR0 : ¬ R0 θ α β) (hEmp : ∀ k : Fin 4, ¬ Emp θ.1 θ.2 (tab x α β k))
    (hq4C : Fintype.card F = 4 → ndt0 x α β = 0 → #(BLs θ α β) ≤ 1)
    (hq4B1 : Fintype.card F = 4 → ndt0 x α β = 1 → ncross x α β θ = 0 →
      nrr0 x α β θ = 1 → #(BLs θ α β) ≤ 1)
    (hq4B2 : Fintype.card F = 4 → ndt0 x α β = 1 →
      x 0 + x 1 = x 2 + x 3 → x 0 + x 2 = x 1 + x 3 →
      x 0 + x 3 = x 1 + x 2 → rr θ.1 θ.2 β = 0 → #(BLs θ α β) ≤ 1) :
    (#(goodUnion x α β θ) : ℤ) ≥
      6 * (Fintype.card F : ℤ) ^ 2 - 17 * Fintype.card F + 11 -
        perThetaLoss x α β θ := by
  classical
  obtain ⟨k, -, -, hkdt, -⟩ := exists_two_dt_ne hndt
  have hb2 : #(BLs θ α β) ≤ 2 := card_BLs_le hx hInd hkdt
  have hS1 := sum_Ev_lb hx hInd hq hEmp
  have hN3 := starSet_card_le' hx hInd hb2 hq hEmp
  have hIsum := Isum_le hx hInd hR0 hndt hq
  have hdef := deficit_eq hx hb2
  have harith := per_theta_params hx hInd hndt hq hR0 hb2 hq4C hq4B1 hq4B2
  -- Combine with S1 / Isum / N3 bounds.
  have hU : (#(goodUnion x α β θ) : ℤ) =
      (∑ p ∈ pairs4, (#(Ev x α β θ p.1 p.2) : ℤ)) - Isum x α β θ -
        2 * #(starSet x α β θ) - 2 * (#(BLs θ α β) : ℤ) := by
    linarith only [hdef]
  exact combine_bounds (S1 := ∑ p ∈ pairs4, (#(Ev x α β θ p.1 p.2) : ℤ))
    (IsumV := (Isum x α β θ : ℤ)) (N3 := (#(starSet x α β θ) : ℤ))
    (U := (#(goodUnion x α β θ) : ℤ)) (q := (Fintype.card F : ℤ))
    (c := (ncross x α β θ : ℤ)) (r := (nrr0 x α β θ : ℤ))
    (b := (#(BLs θ α β) : ℤ)) (L := (largeCount x α β θ : ℤ))
    (bad := (badCount x α β θ : ℤ)) (extra := (extraCount x α β θ : ℤ))
    (loss := perThetaLoss x α β θ)
    hU hS1 hIsum hN3 harith

/-- `goodUnion` contains each event. -/
private theorem Ev_subset_goodUnion (hx : Function.Injective x)
    {m n : Fin 4} (hmn : m ≠ n) :
    Ev x α β θ m n ⊆ goodUnion x α β θ := by
  rw [goodUnion_eq_biUnion]
  exact Finset.subset_biUnion_of_mem (fun p => Ev x α β θ p.1 p.2)
    (by unfold pairs4; simp [hmn])

/-- R0 bound: `U_θ ≥ q²`. -/
private theorem goodUnion_card_ge_of_R0 (hx : Function.Injective x)
    (hInd : Ind α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F)
    (hR0 : R0 θ α β) :
    (#(goodUnion x α β θ) : ℤ) ≥ (Fintype.card F : ℤ) ^ 2 := by
  obtain ⟨m, n, hmn, hmdt, hndt'⟩ := exists_two_dt_ne hndt
  have hz : ∀ k : Fin 4, dt (tab x α β k) ≠ 0 →
      (Fintype.card F : ℤ) ≤ #(Zs θ.1 θ.2 (tab x α β k)) := by
    intro k hkdt
    have hrr : rr θ.1 θ.2 (tab x α β k) = 0 := by
      rw [rr_tab, hR0.1, hR0.2]
      ring
    have hEmp : ¬ Emp θ.1 θ.2 (tab x α β k) := by
      intro hEmp
      obtain ⟨h1, h2, h3⟩ := hEmp
      have hdt : dt (tab x α β k) = 0 := by
        have h := dt_eq θ.1 θ.2 (tab x α β k)
        rw [h3] at h
        -- Ac/Bc forms
        have h1' : (tab x α β k) 2 + θ.1 * (tab x α β k) 3 = 0 := h1
        have h2' : (tab x α β k) 1 + θ.2 * (tab x α β k) 3 = 0 := h2
        rw [h1', h2'] at h
        simpa using h.symm
      exact hkdt hdt
    have h := Zs_tab_lb (x := x) (θ := θ) hInd k
    rw [if_neg hEmp] at h
    have hcross : ¬ (dt (tab x α β k) = 0 ∧
        rr θ.1 θ.2 (tab x α β k) ≠ 0) := fun hc => hkdt hc.1
    rw [if_neg hcross, if_pos hrr] at h
    exact_mod_cast h
  have hEv : (#(Ev x α β θ m n) : ℤ) ≥ (Fintype.card F : ℤ) ^ 2 := by
    rw [card_Ev hx hmn]
    push_cast
    have hm := hz m hmdt
    have hn := hz n hndt'
    nlinarith [mul_le_mul hm hn (by positivity : (0 : ℤ) ≤ Fintype.card F)
      (by positivity : (0 : ℤ) ≤ #(Zs θ.1 θ.2 (tab x α β m)))]
  have hsub := Finset.card_le_card (Ev_subset_goodUnion (α := α) (β := β) (θ := θ) hx hmn)
  have hsub' : (#(Ev x α β θ m n) : ℤ) ≤ #(goodUnion x α β θ) := by
    exact_mod_cast hsub
  linarith

/-- Emp bound (non-R0): `U_θ ≥ 3(q-1)² - 6`, with the improved
`5q² - 8q - 3` when `ndt0 = 2`. -/
private theorem goodUnion_card_ge_of_emp (hx : Function.Injective x)
    (hInd : Ind α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F)
    (hR0 : ¬ R0 θ α β) {k : Fin 4} (hk : Emp θ.1 θ.2 (tab x α β k)) :
    (#(goodUnion x α β θ) : ℤ) ≥
      3 * ((Fintype.card F : ℤ) - 1) ^ 2 - 6 ∧
    (ndt0 x α β = 2 →
      (#(goodUnion x α β θ) : ℤ) ≥ 5 * (Fintype.card F : ℤ) ^ 2 -
        8 * Fintype.card F - 3) := by
  classical
  have hb0 : #(BLs θ α β) = 0 := by
    have hsub : BLs θ α β ⊆ Zs θ.1 θ.2 (tab x α β k) :=
      BLs_subset_tab k
    have hcard := Finset.card_le_card hsub
    rw [Zs_emp_card hInd hk] at hcard
    omega
  have hb2 : #(BLs θ α β) ≤ 2 := by omega
  have hdef := deficit_eq hx hb2
  have hIsum : (Isum x α β θ : ℤ) ≤ 6 := by
    have hL0 : largeCount x α β θ = 0 := by
      apply largeCount_eq_zero_of_nrr0_pos hx hR0
      unfold nrr0
      rw [Finset.card_pos]
      exact ⟨k, by simp [hk.2.2]⟩
    have h := Isum_le hx hInd hR0 hndt hq
    rw [hb0, hL0] at h
    have hbad0 : badCount x α β θ = 0 := by
      have := badCount_le_largeCount (x := x) (α := α) (β := β) (θ := θ)
      omega
    have hextra0 : extraCount x α β θ = 0 := by
      have := extraCount_le_largeCount (x := x) (α := α) (β := β) (θ := θ)
      omega
    rw [hbad0, hextra0] at h
    push_cast at h
    linarith
  have hN3 : (#(starSet x α β θ) : ℤ) = 0 := by
    have hEmpAll : ∀ l : Fin 4, l ≠ k → ¬ Emp θ.1 θ.2 (tab x α β l) :=
      fun l hl hEmp => emp_unique hx hInd (Ne.symm hl) hk hEmp
    -- centre bound needs Emp excluded for all tables; use b = 0 directly:
    -- star lines lie in constLines BL or have a centre in BL; with BL empty
    -- the centre bound argument gives 0 via card_starSet_le and centres.
    have hstar := card_starSet_le hx hb2
    have hcentre : ∀ m : Fin 4, #(centre x α β θ m) = 0 := by
      intro m
      by_cases hm : m = k
      · subst hm
        -- centre m ⊆ constLines (Zs tab m)?? use card_centre_le cases
        have h := card_centre_le (θ := θ) hx hInd m
        by_cases hcross : dt (tab x α β m) = 0 ∧
            rr θ.1 θ.2 (tab x α β m) ≠ 0
        · rw [if_pos hcross, hb0] at h
          simpa using h
        · rw [if_neg hcross] at h
          by_cases hline : rr θ.1 θ.2 (tab x α β m) = 0 ∧
              ¬ Emp θ.1 θ.2 (tab x α β m)
          · rw [if_pos hline, hb0] at h
            simpa using h
          · rw [if_neg hline] at h
            simpa using h
      · have h := card_centre_le (θ := θ) hx hInd m
        by_cases hcross : dt (tab x α β m) = 0 ∧
            rr θ.1 θ.2 (tab x α β m) ≠ 0
        · rw [if_pos hcross, hb0] at h
          simpa using h
        · rw [if_neg hcross] at h
          by_cases hline : rr θ.1 θ.2 (tab x α β m) = 0 ∧
              ¬ Emp θ.1 θ.2 (tab x α β m)
          · rw [if_pos hline, hb0] at h
            simpa using h
          · rw [if_neg hline] at h
            simpa using h
    have : #(starSet x α β θ) = 0 := by
      refine Nat.eq_zero_of_le_zero ?_
      refine hstar.trans_eq ?_
      rw [Fin.sum_univ_four, hcentre 0, hcentre 1, hcentre 2, hcentre 3]
    rw [this]
    simp
  -- Table sizes: z_k = 0, other tables ≥ q-1 (cross ≥ 2q-1).
  have hz : ∀ l : Fin 4, l ≠ k →
      ((Fintype.card F : ℤ) - 1) ≤ #(Zs θ.1 θ.2 (tab x α β l)) ∧
      (dt (tab x α β l) = 0 →
        (2 * Fintype.card F - 1 : ℤ) ≤ #(Zs θ.1 θ.2 (tab x α β l))) := by
    intro l hl
    have hEmp : ¬ Emp θ.1 θ.2 (tab x α β l) :=
      fun hEmp => emp_unique hx hInd (Ne.symm hl) hk hEmp
    have h := Zs_tab_lb (x := x) (θ := θ) hInd l
    rw [if_neg hEmp] at h
    constructor
    · by_cases hcross : dt (tab x α β l) = 0 ∧
          rr θ.1 θ.2 (tab x α β l) ≠ 0
      · rw [if_pos hcross] at h
        have h' : ((2 * Fintype.card F - 1 : ℕ) : ℤ) ≤
            #(Zs θ.1 θ.2 (tab x α β l)) := by exact_mod_cast h
        have h1 : 1 ≤ 2 * Fintype.card F := by omega
        zify [h1] at h'
        push_cast at h'
        have hq' : (4 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq
        linarith
      · rw [if_neg hcross] at h
        by_cases hrr : rr θ.1 θ.2 (tab x α β l) = 0
        · rw [if_pos hrr] at h
          have h' : (Fintype.card F : ℤ) ≤ #(Zs θ.1 θ.2 (tab x α β l)) := by
            exact_mod_cast h
          linarith
        · rw [if_neg hrr] at h
          have h' : ((Fintype.card F - 1 : ℕ) : ℤ) ≤
              #(Zs θ.1 θ.2 (tab x α β l)) := by exact_mod_cast h
          have h1 : 1 ≤ Fintype.card F := by omega
          zify [h1] at h'
          push_cast at h'
          linarith
    · intro hdt
      -- Emp table k has dt = 0, so rr tab l ≠ 0 (else R0 via two rr=0 tables)
      have hrr : rr θ.1 θ.2 (tab x α β l) ≠ 0 := by
        intro hrr
        have hrpos : 1 < nrr0 x α β θ := by
          unfold nrr0
          have hsub : ({k, l} : Finset (Fin 4)) ⊆
              univ.filter (fun j : Fin 4 => rr θ.1 θ.2 (tab x α β j) = 0) := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hj with rfl | rfl
            · exact hk.2.2
            · exact hrr
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hl)] at hcard
          omega
        have := nrr0_le_one hx hR0
        omega
      rw [if_pos ⟨hdt, hrr⟩] at h
      have h' : ((2 * Fintype.card F - 1 : ℕ) : ℤ) ≤
          #(Zs θ.1 θ.2 (tab x α β l)) := by exact_mod_cast h
      have h1 : 1 ≤ 2 * Fintype.card F := by omega
      zify [h1] at h'
      push_cast at h'
      linarith
  -- Event sum lower bound by cases on k.
  have hS1 : (∑ p ∈ pairs4, (#(Ev x α β θ p.1 p.2) : ℤ)) ≥
      3 * ((Fintype.card F : ℤ) - 1) ^ 2 := by
    rw [sum_pairs4]
    have hpair : ∀ m n : Fin 4, m ≠ n → m ≠ k → n ≠ k →
        (#(Ev x α β θ m n) : ℤ) ≥ ((Fintype.card F : ℤ) - 1) ^ 2 := by
      intro m n hmn hm hn
      rw [card_Ev hx hmn]
      push_cast
      have hm' := (hz m hm).1
      have hn' := (hz n hn).1
      have hq' : (4 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq
      nlinarith [mul_le_mul hm' hn' (by omega : (0 : ℤ) ≤ Fintype.card F - 1)
        (by positivity : (0 : ℤ) ≤ #(Zs θ.1 θ.2 (tab x α β m)))]
    have hEvnn : ∀ m n : Fin 4, (0 : ℤ) ≤ #(Ev x α β θ m n) := by
      intro m n
      positivity
    fin_cases k <;> simp only [] at *
    · have h12 := hpair 1 2 (by decide) (by decide) (by decide)
      have h13 := hpair 1 3 (by decide) (by decide) (by decide)
      have h23 := hpair 2 3 (by decide) (by decide) (by decide)
      nlinarith [hEvnn 0 1, hEvnn 0 2, hEvnn 0 3]
    · have h02 := hpair 0 2 (by decide) (by decide) (by decide)
      have h03 := hpair 0 3 (by decide) (by decide) (by decide)
      have h23 := hpair 2 3 (by decide) (by decide) (by decide)
      nlinarith [hEvnn 0 1, hEvnn 1 2, hEvnn 1 3]
    · have h01 := hpair 0 1 (by decide) (by decide) (by decide)
      have h03 := hpair 0 3 (by decide) (by decide) (by decide)
      have h13 := hpair 1 3 (by decide) (by decide) (by decide)
      nlinarith [hEvnn 0 2, hEvnn 1 2, hEvnn 2 3]
    · have h01 := hpair 0 1 (by decide) (by decide) (by decide)
      have h02 := hpair 0 2 (by decide) (by decide) (by decide)
      have h12 := hpair 1 2 (by decide) (by decide) (by decide)
      nlinarith [hEvnn 0 3, hEvnn 1 3, hEvnn 2 3]
  constructor
  · rw [hb0] at hdef
    push_cast at hdef
    linarith [hS1, hIsum, hN3, hdef]
  · intro hd2
    -- Improved S1: another dt=0 table l ≠ k is cross.
    have hkdt : dt (tab x α β k) = 0 := by
      obtain ⟨h1, h2, h3⟩ := hk
      have h := dt_eq θ.1 θ.2 (tab x α β k)
      rw [h3, h1, h2] at h
      simpa using h.symm
    obtain ⟨l, hl, hldt⟩ : ∃ l : Fin 4, l ≠ k ∧ dt (tab x α β l) = 0 := by
      by_contra hcon
      push Not at hcon
      have hsub : (univ.filter fun j : Fin 4 => dt (tab x α β j) = 0) ⊆ {k} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_cases hjk : j = k
        · simp [hjk]
        · exact absurd hj (hcon j hjk)
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hcard
      unfold ndt0 at hd2
      omega
    have hS1' : (∑ p ∈ pairs4, (#(Ev x α β θ p.1 p.2) : ℤ)) ≥
        5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 := by
      rw [sum_pairs4]
      have hpair : ∀ m n : Fin 4, m ≠ n → m ≠ k → n ≠ k →
          (#(Ev x α β θ m n) : ℤ) ≥ ((Fintype.card F : ℤ) - 1) ^ 2 := by
        intro m n hmn hm hn
        rw [card_Ev hx hmn]
        push_cast
        have hm' := (hz m hm).1
        have hn' := (hz n hn).1
        have hq' : (4 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq
        nlinarith [mul_le_mul hm' hn' (by omega : (0 : ℤ) ≤ Fintype.card F - 1)
          (by positivity : (0 : ℤ) ≤ #(Zs θ.1 θ.2 (tab x α β m)))]
      have hpairCross : ∀ m n : Fin 4, m ≠ n → m ≠ k → n ≠ k →
          (m = l ∨ n = l) →
          (#(Ev x α β θ m n) : ℤ) ≥
            (2 * Fintype.card F - 1) * ((Fintype.card F : ℤ) - 1) := by
        intro m n hmn hm hn hlm
        rw [card_Ev hx hmn]
        push_cast
        have hq' : (4 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq
        have hlz := (hz l hl).2 hldt
        have hmz := (hz m hm).1
        have hnz := (hz n hn).1
        rcases hlm with rfl | rfl
        · nlinarith [mul_le_mul hlz hnz (by omega : (0 : ℤ) ≤ Fintype.card F - 1)
            (by positivity : (0 : ℤ) ≤ #(Zs θ.1 θ.2 (tab x α β m)))]
        · nlinarith [mul_le_mul hlz hmz (by omega : (0 : ℤ) ≤ Fintype.card F - 1)
            (by positivity : (0 : ℤ) ≤ #(Zs θ.1 θ.2 (tab x α β n)))]
      have hEvnn : ∀ m n : Fin 4, (0 : ℤ) ≤ #(Ev x α β θ m n) := by
        intro m n
        positivity
      fin_cases k <;> fin_cases l
      · exact absurd rfl hl
      · linarith [hpairCross 1 2 (by decide) (by decide) (by decide) (Or.inl rfl), hpairCross 1 3 (by decide) (by decide) (by decide) (Or.inl rfl), hpair 2 3 (by decide) (by decide) (by decide), hEvnn 0 1, hEvnn 0 2, hEvnn 0 3, hEvnn 1 2, hEvnn 1 3, hEvnn 2 3, show 2 * ((2 * (Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1)) + ((Fintype.card F : ℤ) - 1) ^ 2 = 5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 by ring]
      · linarith [hpairCross 1 2 (by decide) (by decide) (by decide) (Or.inr rfl), hpair 1 3 (by decide) (by decide) (by decide), hpairCross 2 3 (by decide) (by decide) (by decide) (Or.inl rfl), hEvnn 0 1, hEvnn 0 2, hEvnn 0 3, hEvnn 1 2, hEvnn 1 3, hEvnn 2 3, show 2 * ((2 * (Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1)) + ((Fintype.card F : ℤ) - 1) ^ 2 = 5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 by ring]
      · linarith [hpair 1 2 (by decide) (by decide) (by decide), hpairCross 1 3 (by decide) (by decide) (by decide) (Or.inr rfl), hpairCross 2 3 (by decide) (by decide) (by decide) (Or.inr rfl), hEvnn 0 1, hEvnn 0 2, hEvnn 0 3, hEvnn 1 2, hEvnn 1 3, hEvnn 2 3, show 2 * ((2 * (Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1)) + ((Fintype.card F : ℤ) - 1) ^ 2 = 5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 by ring]
      · linarith [hpairCross 0 2 (by decide) (by decide) (by decide) (Or.inl rfl), hpairCross 0 3 (by decide) (by decide) (by decide) (Or.inl rfl), hpair 2 3 (by decide) (by decide) (by decide), hEvnn 0 1, hEvnn 0 2, hEvnn 0 3, hEvnn 1 2, hEvnn 1 3, hEvnn 2 3, show 2 * ((2 * (Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1)) + ((Fintype.card F : ℤ) - 1) ^ 2 = 5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 by ring]
      · exact absurd rfl hl
      · linarith [hpairCross 0 2 (by decide) (by decide) (by decide) (Or.inr rfl), hpair 0 3 (by decide) (by decide) (by decide), hpairCross 2 3 (by decide) (by decide) (by decide) (Or.inl rfl), hEvnn 0 1, hEvnn 0 2, hEvnn 0 3, hEvnn 1 2, hEvnn 1 3, hEvnn 2 3, show 2 * ((2 * (Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1)) + ((Fintype.card F : ℤ) - 1) ^ 2 = 5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 by ring]
      · linarith [hpair 0 2 (by decide) (by decide) (by decide), hpairCross 0 3 (by decide) (by decide) (by decide) (Or.inr rfl), hpairCross 2 3 (by decide) (by decide) (by decide) (Or.inr rfl), hEvnn 0 1, hEvnn 0 2, hEvnn 0 3, hEvnn 1 2, hEvnn 1 3, hEvnn 2 3, show 2 * ((2 * (Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1)) + ((Fintype.card F : ℤ) - 1) ^ 2 = 5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 by ring]
      · linarith [hpairCross 0 1 (by decide) (by decide) (by decide) (Or.inl rfl), hpairCross 0 3 (by decide) (by decide) (by decide) (Or.inl rfl), hpair 1 3 (by decide) (by decide) (by decide), hEvnn 0 1, hEvnn 0 2, hEvnn 0 3, hEvnn 1 2, hEvnn 1 3, hEvnn 2 3, show 2 * ((2 * (Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1)) + ((Fintype.card F : ℤ) - 1) ^ 2 = 5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 by ring]
      · linarith [hpairCross 0 1 (by decide) (by decide) (by decide) (Or.inr rfl), hpair 0 3 (by decide) (by decide) (by decide), hpairCross 1 3 (by decide) (by decide) (by decide) (Or.inl rfl), hEvnn 0 1, hEvnn 0 2, hEvnn 0 3, hEvnn 1 2, hEvnn 1 3, hEvnn 2 3, show 2 * ((2 * (Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1)) + ((Fintype.card F : ℤ) - 1) ^ 2 = 5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 by ring]
      · exact absurd rfl hl
      · linarith [hpair 0 1 (by decide) (by decide) (by decide), hpairCross 0 3 (by decide) (by decide) (by decide) (Or.inr rfl), hpairCross 1 3 (by decide) (by decide) (by decide) (Or.inr rfl), hEvnn 0 1, hEvnn 0 2, hEvnn 0 3, hEvnn 1 2, hEvnn 1 3, hEvnn 2 3, show 2 * ((2 * (Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1)) + ((Fintype.card F : ℤ) - 1) ^ 2 = 5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 by ring]
      · linarith [hpairCross 0 1 (by decide) (by decide) (by decide) (Or.inl rfl), hpairCross 0 2 (by decide) (by decide) (by decide) (Or.inl rfl), hpair 1 2 (by decide) (by decide) (by decide), hEvnn 0 1, hEvnn 0 2, hEvnn 0 3, hEvnn 1 2, hEvnn 1 3, hEvnn 2 3, show 2 * ((2 * (Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1)) + ((Fintype.card F : ℤ) - 1) ^ 2 = 5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 by ring]
      · linarith [hpairCross 0 1 (by decide) (by decide) (by decide) (Or.inr rfl), hpair 0 2 (by decide) (by decide) (by decide), hpairCross 1 2 (by decide) (by decide) (by decide) (Or.inl rfl), hEvnn 0 1, hEvnn 0 2, hEvnn 0 3, hEvnn 1 2, hEvnn 1 3, hEvnn 2 3, show 2 * ((2 * (Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1)) + ((Fintype.card F : ℤ) - 1) ^ 2 = 5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 by ring]
      · linarith [hpair 0 1 (by decide) (by decide) (by decide), hpairCross 0 2 (by decide) (by decide) (by decide) (Or.inr rfl), hpairCross 1 2 (by decide) (by decide) (by decide) (Or.inr rfl), hEvnn 0 1, hEvnn 0 2, hEvnn 0 3, hEvnn 1 2, hEvnn 1 3, hEvnn 2 3, show 2 * ((2 * (Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1)) + ((Fintype.card F : ℤ) - 1) ^ 2 = 5 * (Fintype.card F : ℤ) ^ 2 - 8 * Fintype.card F + 3 by ring]
      · exact absurd rfl hl
    rw [hb0] at hdef
    push_cast at hdef
    linarith [hS1', hIsum, hN3, hdef]

/-- `q = 4` domain is 3-double. -/
private theorem all_coll_of_card_four (hx : Function.Injective x)
    (hqq : Fintype.card F = 4) :
    x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
      x 0 + x 3 = x 1 + x 2 := by
  classical
  have h2 : (2 : F) = 0 := by
    obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
    rw [hqq] at hcard
    have hn : 1 ≤ (n : ℕ) := n.2
    have hp_le : p ≤ 4 := by
      calc p = p ^ 1 := by ring
      _ ≤ p ^ (n : ℕ) := Nat.pow_le_pow_right hp.pos hn
      _ = 4 := hcard.symm
    have hp2 : p = 2 := by
      have hp2le : 2 ≤ p := hp.two_le
      interval_cases p
      · rfl
      · exfalso
        have hdvd : 3 ∣ (3 : ℕ) ^ (n : ℕ) := dvd_pow_self 3 (by omega)
        rw [← hcard] at hdvd
        norm_num at hdvd
      · exact absurd hp (by norm_num)
    rw [hp2] at hchar
    exact CharP.cast_eq_zero F 2
  have hbij : Function.Bijective x :=
    (Fintype.bijective_iff_injective_and_card x).mpr ⟨hx, by simp [hqq]⟩
  have hS : x 0 + x 1 + x 2 + x 3 = 0 := by
    have hsum : ∑ i : Fin 4, x i = ∑ y : F, y := by
      exact Fintype.sum_bijective x hbij (fun i => x i) (fun y => y)
        (fun i => rfl)
    rw [Fin.sum_univ_four] at hsum
    rw [hsum]
    -- sum of all field elements is 0 (card > 2)
    obtain ⟨a, ha0, ha1⟩ : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
      by_contra hcon
      push Not at hcon
      have hsub : (univ : Finset F) ⊆ {0, 1} := by
        intro y _
        by_cases hy0 : y = 0
        · simp [hy0]
        · have : y = 1 := hcon y hy0
          simp [this]
      have hcard := Finset.card_le_card hsub
      simp [hqq] at hcard
    have hmul : a * (∑ y : F, y) = ∑ y : F, y := by
      rw [Finset.mul_sum]
      apply Finset.sum_bij (fun y _ => a * y)
      · intro y _
        exact Finset.mem_univ _
      · intro y _ z _ hyz
        exact mul_left_cancel₀ ha0 hyz
      · intro y _
        exact ⟨a⁻¹ * y, Finset.mem_univ _, by field_simp⟩
      · intro y _
        rfl
    have : (a - 1) * (∑ y : F, y) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ha1)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -hS + (x 0 + x 1) * h2
  · linear_combination -hS + (x 0 + x 2) * h2
  · linear_combination -hS + (x 0 + x 3) * h2

private theorem perThetaLoss_nonneg : 0 ≤ perThetaLoss x α β θ := by
  unfold perThetaLoss
  split_ifs
  · have : (0 : ℤ) ≤ Fintype.card F := by positivity
    omega
  · norm_num
  · exact le_max_left 0 _
  · norm_num

private theorem card_rr_zero_le_two_mul {E : Fin 4 → F} (hE : E ≠ 0) :
    #(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0) ≤
      2 * Fintype.card F := by
  have h := card_rr_zero E hE
  split_ifs at h <;> omega

private theorem sum_indicator_le {E : Fin 4 → F} (hE : E ≠ 0) {c : ℤ}
    (hc : 0 ≤ c) :
    (∑ θ : F × F, if rr θ.1 θ.2 E = 0 then c else 0) ≤
      2 * Fintype.card F * c := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard := card_rr_zero_le_two_mul hE
  have hcard' : ((#(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0) : ℕ) : ℤ) ≤
      2 * Fintype.card F := by exact_mod_cast hcard
  nlinarith [mul_le_mul_of_nonneg_right hcard' hc]

/-- 1-double, `largeCount = 2`: shared non-collision partition is large. -/
private theorem rr_shared_coll0 (h0 : x 0 + x 1 = x 2 + x 3)
    (h1 : x 0 + x 2 ≠ x 1 + x 3) (h2 : x 0 + x 3 ≠ x 1 + x 2)
    (hL : largeCount x α β θ = 2) :
    rr θ.1 θ.2 (pE x α β 0 2 1 3) = 0 := by
  classical
  by_cases hR0 : R0 θ α β
  · rw [rr_pE, hR0.1, hR0.2]
    ring
  · have hnot1 := not_large_coll_and_noncoll hR0 h0 h1
    have hnot2 := not_large_coll_and_noncoll hR0 h0 h2
    by_contra hnot
    unfold largeCount at hL
    rw [if_neg hnot] at hL
    split_ifs at hL with g0 g2 <;> first | omega | (exfalso; tauto)

private theorem rr_shared_coll1 (h0 : x 0 + x 1 ≠ x 2 + x 3)
    (h1 : x 0 + x 2 = x 1 + x 3) (h2 : x 0 + x 3 ≠ x 1 + x 2)
    (hL : largeCount x α β θ = 2) :
    rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 := by
  classical
  by_cases hR0 : R0 θ α β
  · rw [rr_pE, hR0.1, hR0.2]
    ring
  · have hnot0 := not_large_coll_and_noncoll hR0 h1 h0
    have hnot2 := not_large_coll_and_noncoll hR0 h1 h2
    by_contra hnot
    unfold largeCount at hL
    rw [if_neg hnot] at hL
    split_ifs at hL with g1 g2 <;> first | omega | (exfalso; tauto)

private theorem rr_shared_coll2 (h0 : x 0 + x 1 ≠ x 2 + x 3)
    (h1 : x 0 + x 2 ≠ x 1 + x 3) (h2 : x 0 + x 3 = x 1 + x 2)
    (hL : largeCount x α β θ = 2) :
    rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 := by
  classical
  by_cases hR0 : R0 θ α β
  · rw [rr_pE, hR0.1, hR0.2]
    ring
  · have hnot0 := not_large_coll_and_noncoll hR0 h2 h0
    have hnot1 := not_large_coll_and_noncoll hR0 h2 h1
    by_contra hnot
    unfold largeCount at hL
    rw [if_neg hnot] at hL
    split_ifs at hL with g1 g2 <;> first | omega | (exfalso; tauto)

/-- Sum of per-`θ` losses over all `θ`, by domain type. -/
private theorem sum_perThetaLoss_le (hx : Function.Injective x)
    (hInd : Ind α β) (hq : 4 ≤ Fintype.card F) :
    (∑ θ : F × F, perThetaLoss x α β θ) ≤
      if (x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
            x 0 + x 3 = x 1 + x 2) ∧ ndt0 x α β = 0 ∧
          Fintype.card F ≠ 4 then
        2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) + 3)
      else if (x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
            x 0 + x 3 = x 1 + x 2) ∧ ndt0 x α β = 0 ∧
          Fintype.card F = 4 then
        40
      else if (x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧
            x 0 + x 3 ≠ x 1 + x 2) ∨
          (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
            x 0 + x 3 ≠ x 1 + x 2) ∨
          (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧
            x 0 + x 3 = x 1 + x 2) then
        2 * (Fintype.card F : ℤ) * max 0 (9 - (Fintype.card F : ℤ))
      else
        0 := by
  classical
  have hβ : β ≠ 0 := by
    intro hβ
    have h := hInd 0 1 (by simp [hβ])
    exact one_ne_zero h.2
  by_cases hall : x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
      x 0 + x 3 = x 1 + x 2
  · by_cases hd0 : ndt0 x α β = 0
    · by_cases hqq : Fintype.card F = 4
      · rw [if_neg (by omega : ¬ ((x 0 + x 1 = x 2 + x 3 ∧
            x 0 + x 2 = x 1 + x 3 ∧ x 0 + x 3 = x 1 + x 2) ∧
            ndt0 x α β = 0 ∧ Fintype.card F ≠ 4)),
          if_pos ⟨hall, hd0, hqq⟩]
        refine (Finset.sum_le_sum (g := fun θ : F × F =>
            if rr θ.1 θ.2 β = 0 then (5 : ℤ) else 0) fun θ _ => ?_).trans ?_
        · -- pointwise: loss ≤ if rr β = 0 then 5 else 0
          unfold perThetaLoss
          by_cases hrrβ : rr θ.1 θ.2 β = 0
          · rw [if_pos hrrβ]
            split_ifs
            · omega
            · norm_num
            · -- exactly-one impossible under all-coll
              exfalso
              rename_i hone
              rcases hone.1 with ⟨-, h1', -⟩ | ⟨h0', -, -⟩ | ⟨h0', -, -⟩
              · exact h1' hall.2.1
              · exact h0' hall.1
              · exact h0' hall.1
            · norm_num
          · rw [if_neg hrrβ]
            split_ifs with g1 g2 g3
            · -- L = 3 all-coll => rr β = 0
              exfalso
              apply hrrβ
              have hlarge0 : rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 := by
                by_contra hlarge0
                unfold largeCount at g1
                rw [if_neg hlarge0] at g1
                split_ifs at g1 <;> omega
              exact (large_iff_of_coll hall.1).mp hlarge0
            · exfalso
              apply hrrβ
              have hlarge0 : rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 := by
                by_contra hlarge0
                unfold largeCount at g2
                rw [if_neg hlarge0] at g2
                split_ifs at g2 <;> omega
              exact (large_iff_of_coll hall.1).mp hlarge0
            · exfalso
              rcases g3.1 with ⟨-, h1', -⟩ | ⟨h0', -, -⟩ | ⟨h0', -, -⟩
              · exact h1' hall.2.1
              · exact h0' hall.1
              · exact h0' hall.1
            · norm_num
        · have h := sum_indicator_le (E := β) hβ (c := 5) (by norm_num)
          rw [hqq] at h
          push_cast at h
          exact_mod_cast h
      · rw [if_pos ⟨hall, hd0, hqq⟩]
        refine (Finset.sum_le_sum (g := fun θ : F × F =>
            if rr θ.1 θ.2 β = 0 then (Fintype.card F : ℤ) + 3 else 0)
          fun θ _ => ?_).trans ?_
        · unfold perThetaLoss
          by_cases hrrβ : rr θ.1 θ.2 β = 0
          · rw [if_pos hrrβ]
            split_ifs
            · norm_num
            · omega
            · exfalso
              rename_i hone
              rcases hone.1 with ⟨-, h1', -⟩ | ⟨h0', -, -⟩ | ⟨h0', -, -⟩
              · exact h1' hall.2.1
              · exact h0' hall.1
              · exact h0' hall.1
            · have : (0 : ℤ) ≤ Fintype.card F := by positivity
              omega
          · rw [if_neg hrrβ]
            split_ifs with g1 g2 g3
            · exfalso
              apply hrrβ
              have hlarge0 : rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 := by
                by_contra hlarge0
                unfold largeCount at g1
                rw [if_neg hlarge0] at g1
                split_ifs at g1 <;> omega
              exact (large_iff_of_coll hall.1).mp hlarge0
            · exfalso
              apply hrrβ
              have hlarge0 : rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 := by
                by_contra hlarge0
                unfold largeCount at g2
                rw [if_neg hlarge0] at g2
                split_ifs at g2 <;> omega
              exact (large_iff_of_coll hall.1).mp hlarge0
            · exfalso
              rcases g3.1 with ⟨-, h1', -⟩ | ⟨h0', -, -⟩ | ⟨h0', -, -⟩
              · exact h1' hall.2.1
              · exact h0' hall.1
              · exact h0' hall.1
            · norm_num
        · exact sum_indicator_le hβ (by
            have : (0 : ℤ) ≤ Fintype.card F := by positivity
            omega)
    · -- all-coll, d > 0: loss = 0
      rw [if_neg (by
        rintro ⟨-, hd0', -⟩
        exact hd0 hd0'),
        if_neg (by
        rintro ⟨-, hd0', -⟩
        exact hd0 hd0'),
        if_neg (by
          rintro (⟨-, h1', -⟩ | ⟨h0', -, -⟩ | ⟨h0', -, -⟩)
          · exact h1' hall.2.1
          · exact h0' hall.1
          · exact h0' hall.1)]
      refine (Finset.sum_le_sum (g := fun _ : F × F => (0 : ℤ)) fun θ _ => ?_).trans_eq ?_
      · unfold perThetaLoss
        rw [if_neg (by
          rintro ⟨hd0', -⟩
          exact hd0 hd0'),
          if_neg (by
          rintro ⟨hd0', -⟩
          exact hd0 hd0'),
          if_neg (by
            rintro ⟨hone, -⟩
            rcases hone with ⟨-, h1', -⟩ | ⟨h0', -, -⟩ | ⟨h0', -, -⟩
            · exact h1' hall.2.1
            · exact h0' hall.1
            · exact h0' hall.1)]
      · simp
  · by_cases hone : (x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧
        x 0 + x 3 ≠ x 1 + x 2) ∨
        (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
          x 0 + x 3 ≠ x 1 + x 2) ∨
        (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧
          x 0 + x 3 = x 1 + x 2)
    · rw [if_neg (by
        rintro ⟨hall', -⟩
        exact hall hall'),
        if_neg (by
        rintro ⟨hall', -⟩
        exact hall hall'),
        if_pos hone]
      rcases hone with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · refine (Finset.sum_le_sum (g := fun θ : F × F =>
            if rr θ.1 θ.2 (pE x α β 0 2 1 3) = 0 then
              max 0 (9 - (Fintype.card F : ℤ)) else 0) fun θ _ => ?_).trans ?_
        · unfold perThetaLoss
          by_cases hrr : rr θ.1 θ.2 (pE x α β 0 2 1 3) = 0
          · rw [if_pos hrr]
            split_ifs
            · exfalso; exact h1 (by
                rename_i g
                exact g.2.2.1)
            · exfalso; exact h1 (by
                rename_i g
                exact g.2.2.1)
            · norm_num
            · exact le_max_left 0 _
          · rw [if_neg hrr]
            split_ifs with g1 g2 g3
            · exfalso; exact h1 g1.2.2.1
            · exfalso; exact h1 g2.2.2.1
            · exfalso
              exact hrr (rr_shared_coll0 h0 h1 h2 g3.2)
            · norm_num
        · exact sum_indicator_le (pE_ne hInd) (le_max_left 0 _)
      · refine (Finset.sum_le_sum (g := fun θ : F × F =>
            if rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 then
              max 0 (9 - (Fintype.card F : ℤ)) else 0) fun θ _ => ?_).trans ?_
        · unfold perThetaLoss
          by_cases hrr : rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0
          · rw [if_pos hrr]
            split_ifs
            · exfalso; exact h0 (by
                rename_i g
                exact g.2.1)
            · exfalso; exact h0 (by
                rename_i g
                exact g.2.1)
            · norm_num
            · exact le_max_left 0 _
          · rw [if_neg hrr]
            split_ifs with g1 g2 g3
            · exfalso; exact h0 g1.2.1
            · exfalso; exact h0 g2.2.1
            · exfalso
              exact hrr (rr_shared_coll1 h0 h1 h2 g3.2)
            · norm_num
        · exact sum_indicator_le (pE_ne hInd) (le_max_left 0 _)
      · refine (Finset.sum_le_sum (g := fun θ : F × F =>
            if rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 then
              max 0 (9 - (Fintype.card F : ℤ)) else 0) fun θ _ => ?_).trans ?_
        · unfold perThetaLoss
          by_cases hrr : rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0
          · rw [if_pos hrr]
            split_ifs
            · exfalso; exact h0 (by
                rename_i g
                exact g.2.1)
            · exfalso; exact h0 (by
                rename_i g
                exact g.2.1)
            · norm_num
            · exact le_max_left 0 _
          · rw [if_neg hrr]
            split_ifs with g1 g2 g3
            · exfalso; exact h0 g1.2.1
            · exfalso; exact h0 g2.2.1
            · exfalso
              exact hrr (rr_shared_coll2 h0 h1 h2 g3.2)
            · norm_num
        · exact sum_indicator_le (pE_ne hInd) (le_max_left 0 _)
    · -- no collision: loss = 0
      rw [if_neg (by
        rintro ⟨hall', -⟩
        exact hall hall'),
        if_neg (by
        rintro ⟨hall', -⟩
        exact hall hall'),
        if_neg hone]
      refine (Finset.sum_le_sum (g := fun _ : F × F => (0 : ℤ)) fun θ _ => ?_).trans_eq ?_
      · unfold perThetaLoss
        split_ifs with g1 g2 g3
        · exfalso
          exact hall ⟨g1.2.1, g1.2.2.1, g1.2.2.2.1⟩
        · exfalso
          exact hall ⟨g2.2.1, g2.2.2.1, g2.2.2.2.1⟩
        · exfalso
          exact hone g3.1
        · norm_num
      · simp

private theorem assembly_arith (q d emploss exc : ℤ) (hq : 4 ≤ q)
    (hd : d = 0 ∨ d = 1 ∨ d = 2)
    (hemp : emploss = if d = 2 then max 0 (q ^ 2 - 9 * q + 14)
      else max 0 (3 * q ^ 2 - 11 * q + 14))
    (hexc : exc ≤ 0 ∨ (d = 0 ∧ q = 4 ∧ exc ≤ 40) ∨
      (d = 0 ∧ q ≠ 4 ∧ exc ≤ 2 * q * (q + 3)) ∨
      (q ≠ 4 ∧ exc ≤ 2 * q * max 0 (9 - q))) :
    q ^ 2 * (6 * q ^ 2 - 17 * q + 11) -
      (2 * ((6 * q ^ 2 - 17 * q + 11) - q ^ 2) + d * emploss + exc) ≥
      6 * q ^ 4 - 22 * q ^ 3 + 28 * q ^ 2 - 11 * q := by
  have hmax1 : max 0 (3 * q ^ 2 - 11 * q + 14) ≤
      3 * q ^ 2 - 11 * q + 14 :=
    max_le (by nlinarith [hq, sq_nonneg (q - 4)]) le_rfl
  have hmax2 : max 0 (q ^ 2 - 9 * q + 14) ≤ q ^ 2 - 9 * q + 20 :=
    max_le (by nlinarith [hq, sq_nonneg (q - 4)]) (by omega)
  have hmax3 : 2 * q * max 0 (9 - q) ≤ 40 := by
    by_cases hq9 : q ≤ 9
    · have h : max 0 (9 - q) = 9 - q := max_eq_right (by omega)
      rw [h]
      by_cases hq4 : q = 4
      · rw [hq4]; norm_num
      · nlinarith [mul_nonneg (show (0:ℤ) ≤ q - 4 by omega)
          (show (0:ℤ) ≤ q - 5 by omega)]
    · have h : max 0 (9 - q) = 0 := max_eq_left (by omega)
      rw [h]
      norm_num
  suffices h : 0 ≤ 5 * q ^ 3 - 27 * q ^ 2 + 45 * q - 22 - d * emploss - exc by
    linarith only [h]
  by_cases hq4eq : q = 4
  · subst hq4eq
    rcases hd with rfl | rfl | rfl <;> rcases hexc with
      hexc | ⟨hd0, -, hexc⟩ | ⟨hd0, hq4, hexc⟩ | ⟨hq4, hexc⟩ <;>
      rw [hemp] <;> norm_num at * <;> omega
  · have hq5 : 5 ≤ q := by omega
    rcases hd with rfl | rfl | rfl <;> rcases hexc with
      hexc | ⟨hd0, hq4, hexc⟩ | ⟨hd0, hq4, hexc⟩ | ⟨hq4, hexc⟩ <;>
      rw [hemp] <;> split_ifs <;>
      nlinarith [hq5, hexc, hmax1, hmax2, hmax3, sq_nonneg (q - 5),
        mul_nonneg (show (0:ℤ) ≤ q - 5 by omega) (sq_nonneg (q - 5)),
        mul_nonneg (show (0:ℤ) ≤ q by omega) (sq_nonneg (q - 5))]

/-- Classes B/C assembly (`ndt0 ≤ 2`), modulo the `q = 4` repairs. -/
private theorem assembly_BC (hx : Function.Injective x) (hInd : Ind α β)
    (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F)
    (hq4C : ∀ θ : F × F, Fintype.card F = 4 → ndt0 x α β = 0 →
      #(BLs θ α β) ≤ 1)
    (hq4B1 : ∀ θ : F × F, Fintype.card F = 4 → ndt0 x α β = 1 →
      ncross x α β θ = 0 → nrr0 x α β θ = 1 → #(BLs θ α β) ≤ 1)
    (hq4B2 : ∀ θ : F × F, Fintype.card F = 4 → ndt0 x α β = 1 →
      x 0 + x 1 = x 2 + x 3 → x 0 + x 2 = x 1 + x 3 →
      x 0 + x 3 = x 1 + x 2 → rr θ.1 θ.2 β = 0 → #(BLs θ α β) ≤ 1) :
    Gq (Fintype.card F) ≤ ∑ θ : F × F, #(goodUnion x α β θ) := by
  classical
  set q : ℤ := (Fintype.card F : ℤ) with hqdef
  have hq' : 4 ≤ q := by rw [hqdef]; exact_mod_cast hq
  set T : ℤ := 6 * q ^ 2 - 17 * q + 11 with hTdef
  set emploss : ℤ := if ndt0 x α β = 2 then
      max 0 (q ^ 2 - 9 * q + 14)
    else
      max 0 (3 * q ^ 2 - 11 * q + 14) with hemplossdef
  have hemplossnn : 0 ≤ emploss := by
    rw [hemplossdef]
    split_ifs <;> exact le_max_left 0 _
  have hTq : 0 ≤ T - q ^ 2 := by rw [hTdef]; nlinarith [hq']
  -- Per-θ bound with unified loss.
  have hper : ∀ θ : F × F, (#(goodUnion x α β θ) : ℤ) ≥ T -
      ((if R0 θ α β then T - q ^ 2 else 0) +
        (if ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k) then emploss else 0) +
        perThetaLoss x α β θ) := by
    intro θ
    by_cases hR0 : R0 θ α β
    · rw [if_pos hR0]
      have h := goodUnion_card_ge_of_R0 hx hInd hndt hq hR0
      have hlossnn := perThetaLoss_nonneg (x := x) (α := α) (β := β) (θ := θ)
      split_ifs <;> linarith
    · rw [if_neg hR0]
      by_cases hEmp : ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k)
      · rw [if_pos hEmp]
        obtain ⟨k, hk⟩ := hEmp
        obtain ⟨h1, h2⟩ := goodUnion_card_ge_of_emp hx hInd hndt hq hR0 hk
        have hlossnn := perThetaLoss_nonneg (x := x) (α := α) (β := β) (θ := θ)
        by_cases hd2 : ndt0 x α β = 2
        · have h2' := h2 hd2
          rw [hemplossdef, if_pos hd2]
          have hmax : q ^ 2 - 9 * q + 14 ≤ max 0 (q ^ 2 - 9 * q + 14) :=
            le_max_right 0 _
          rw [hTdef, hqdef] at *
          push_cast at h2'
          linarith
        · rw [hemplossdef, if_neg hd2]
          have hmax : 3 * q ^ 2 - 11 * q + 14 ≤
              max 0 (3 * q ^ 2 - 11 * q + 14) := le_max_right 0 _
          rw [hTdef, hqdef] at *
          push_cast at h1
          nlinarith [h1, hlossnn, hmax]
      · rw [if_neg hEmp]
        have hEmpAll : ∀ k : Fin 4, ¬ Emp θ.1 θ.2 (tab x α β k) :=
          fun k hk => hEmp ⟨k, hk⟩
        have h := per_theta_ge hx hInd hndt hq hR0 hEmpAll
          (hq4C θ) (hq4B1 θ) (hq4B2 θ)
        rw [hTdef, hqdef] at *
        push_cast at h
        linarith
  -- Sum losses.
  have hR0count : (∑ θ : F × F, if R0 θ α β then T - q ^ 2 else 0) ≤
      2 * (T - q ^ 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨k, -, -, hkdt, -⟩ := exists_two_dt_ne hndt
    have hcard := card_R0_le hx hInd hkdt
    have hcard' : ((#(univ.filter fun θ : F × F => R0 θ α β) : ℕ) : ℤ) ≤ 2 := by
      exact_mod_cast hcard
    nlinarith [mul_le_mul_of_nonneg_right hcard' hTq]
  have hEmpcount : (∑ θ : F × F,
        if ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k) then emploss else 0) ≤
      ndt0 x α β * emploss := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard := card_emp_le (x := x) hInd
    have hcard' : ((#(univ.filter fun θ : F × F =>
        ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k)) : ℕ) : ℤ) ≤
        ndt0 x α β := by exact_mod_cast hcard
    nlinarith [mul_le_mul_of_nonneg_right hcard' hemplossnn]
  have hExc := sum_perThetaLoss_le hx hInd hq
  -- Total integer bound.
  have hsum : (∑ θ : F × F, (#(goodUnion x α β θ) : ℤ)) ≥
      q ^ 2 * T - (2 * (T - q ^ 2) + ndt0 x α β * emploss +
        (∑ θ : F × F, perThetaLoss x α β θ)) := by
    have hcardθ : (∑ θ : F × F, T) = q ^ 2 * T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
      push_cast
      rw [hqdef]
      ring
    calc (∑ θ : F × F, (#(goodUnion x α β θ) : ℤ))
        ≥ ∑ θ : F × F, (T - ((if R0 θ α β then T - q ^ 2 else 0) +
            (if ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k) then emploss else 0) +
            perThetaLoss x α β θ)) :=
          Finset.sum_le_sum fun θ _ => hper θ
      _ = q ^ 2 * T - ((∑ θ : F × F, if R0 θ α β then T - q ^ 2 else 0) +
            (∑ θ : F × F,
              if ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k) then emploss else 0) +
            (∑ θ : F × F, perThetaLoss x α β θ)) := by
          rw [Finset.sum_sub_distrib, hcardθ, Finset.sum_add_distrib,
            Finset.sum_add_distrib]
      _ ≥ q ^ 2 * T - (2 * (T - q ^ 2) + ndt0 x α β * emploss +
            (∑ θ : F × F, perThetaLoss x α β θ)) := by
          linarith [hR0count, hEmpcount]
  -- Final arithmetic by domain / d / q cases.
  have hfinal : q ^ 2 * T - (2 * (T - q ^ 2) + ndt0 x α β * emploss +
        (∑ θ : F × F, perThetaLoss x α β θ)) ≥
      6 * q ^ 4 - 22 * q ^ 3 + 28 * q ^ 2 - 11 * q := by
    rw [hTdef]
    have hdZ : (ndt0 x α β : ℤ) = 0 ∨ (ndt0 x α β : ℤ) = 1 ∨
        (ndt0 x α β : ℤ) = 2 := by
      have hd : ndt0 x α β = 0 ∨ ndt0 x α β = 1 ∨ ndt0 x α β = 2 := by omega
      rcases hd with h | h | h <;> simp [h]
    have hemp : emploss = if (ndt0 x α β : ℤ) = 2 then
          max 0 (q ^ 2 - 9 * q + 14)
        else max 0 (3 * q ^ 2 - 11 * q + 14) := by
      rw [hemplossdef]
      by_cases hd2 : ndt0 x α β = 2
      · simp [hd2]
      · have hd2' : ¬ ((ndt0 x α β : ℤ) = 2) := by exact_mod_cast hd2
        simp [hd2, hd2']
    have hexcDisj : (∑ θ : F × F, perThetaLoss x α β θ) ≤ 0 ∨
        ((ndt0 x α β : ℤ) = 0 ∧ q = 4 ∧
          (∑ θ : F × F, perThetaLoss x α β θ) ≤ 40) ∨
        ((ndt0 x α β : ℤ) = 0 ∧ q ≠ 4 ∧
          (∑ θ : F × F, perThetaLoss x α β θ) ≤ 2 * q * (q + 3)) ∨
        (q ≠ 4 ∧ (∑ θ : F × F, perThetaLoss x α β θ) ≤
          2 * q * max 0 (9 - q)) := by
      by_cases hall : x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
          x 0 + x 3 = x 1 + x 2
      · by_cases hd0 : ndt0 x α β = 0
        · by_cases hqq : Fintype.card F = 4
          · rw [if_neg (by
                rintro ⟨-, -, hqq'⟩
                exact hqq' hqq),
              if_pos ⟨hall, hd0, hqq⟩] at hExc
            right; left
            refine ⟨by simp [hd0], by rw [hqdef]; exact_mod_cast hqq, ?_⟩
            exact_mod_cast hExc
          · rw [if_pos ⟨hall, hd0, hqq⟩] at hExc
            right; right; left
            refine ⟨by simp [hd0], ?_, ?_⟩
            · rw [hqdef]
              intro h
              apply hqq
              exact_mod_cast h
            · push_cast at hExc
              rw [← hqdef] at hExc
              exact hExc
        · rw [if_neg (by
              rintro ⟨-, hd0', -⟩
              exact hd0 hd0'),
            if_neg (by
              rintro ⟨-, hd0', -⟩
              exact hd0 hd0'),
            if_neg (by
              rintro (⟨-, h1', -⟩ | ⟨h0', -, -⟩ | ⟨h0', -, -⟩)
              · exact h1' hall.2.1
              · exact h0' hall.1
              · exact h0' hall.1)] at hExc
          left
          exact_mod_cast hExc
      · by_cases hone : (x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧
            x 0 + x 3 ≠ x 1 + x 2) ∨
            (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
              x 0 + x 3 ≠ x 1 + x 2) ∨
            (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧
              x 0 + x 3 = x 1 + x 2)
        · rw [if_neg (by
              rintro ⟨hall', -⟩
              exact hall hall'),
            if_neg (by
              rintro ⟨hall', -⟩
              exact hall hall'),
            if_pos hone] at hExc
          by_cases hqq : Fintype.card F = 4
          · exact absurd (all_coll_of_card_four hx hqq) hall
          · right; right; right
            refine ⟨?_, ?_⟩
            · rw [hqdef]
              intro h
              apply hqq
              exact_mod_cast h
            · push_cast at hExc
              rw [← hqdef] at hExc
              exact hExc
        · rw [if_neg (by
              rintro ⟨hall', -⟩
              exact hall hall'),
            if_neg (by
              rintro ⟨hall', -⟩
              exact hall hall'),
            if_neg hone] at hExc
          left
          exact_mod_cast hExc
    exact assembly_arith q (ndt0 x α β : ℤ) emploss
      (∑ θ : F × F, perThetaLoss x α β θ) hq' hdZ hemp hexcDisj
  have hG : ((Gq (Fintype.card F) : ℕ) : ℤ) =
      6 * q ^ 4 - 22 * q ^ 3 + 28 * q ^ 2 - 11 * q := by
    rw [Gq_cast hq, hqdef]
  have hsum' : ((∑ θ : F × F, #(goodUnion x α β θ) : ℕ) : ℤ) =
      ∑ θ : F × F, (#(goodUnion x α β θ) : ℤ) := by push_cast; ring
  have : ((Gq (Fintype.card F) : ℕ) : ℤ) ≤
      ((∑ θ : F × F, #(goodUnion x α β θ) : ℕ) : ℤ) := by
    rw [hG, hsum']
    linarith [hsum, hfinal]
  exact_mod_cast this

end S4

end FoldD1
