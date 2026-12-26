module

public import CancellativeFive.Variation
public import CancellativeFive.Newton

@[expose] public section

/-! Hessian bound of the support reduction: for a four-set `D` in the support of a
maximiser, the second variation along `1_D − 4x` gives
`∑_{P⊂D, |P|=2} d(P) ≤ 160λ`, where `d(P) = ∑_{E⊇P} x(E∖P)`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pair degree `d(P) = ∑_{E ⊇ P} x(E∖P)`. -/
def pdeg (H : Finset (Finset V)) (x : V → ℝ) (P : Finset V) : ℝ :=
  ∑ E ∈ H.filter (P ⊆ ·), ∏ k ∈ E \ P, x k

theorem prod_inv_cancel {x : V → ℝ} {E P : Finset V} (hP : P ⊆ E) (hx : ∀ i ∈ P, x i ≠ 0) :
    (∏ k ∈ E, x k) * ∏ k ∈ P, (1 / x k) = ∏ k ∈ E \ P, x k := by
  rw [← prod_sdiff hP, mul_assoc, ← prod_mul_distrib]
  rw [prod_congr rfl (fun i hi => mul_one_div_cancel (hx i hi)), prod_const_one, mul_one]

theorem hessian {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) {x : V → ℝ}
    (hx : IsMax H x) {D : Finset V} (hD : D ⊆ supp x) (hD4 : D.card = 4) :
    ∑ P ∈ D.powersetCard 2, pdeg H x P ≤ 160 * poly H x := by
  set S := supp x
  have x0 := hx.1.1
  have xS : ∀ i ∈ S, x i ≠ 0 := fun i hi => (mem_filter.mp hi).2
  have xnS : ∀ i, i ∉ S → x i = 0 := fun i hi => by simpa [S, supp] using hi
  set ind : V → ℝ := fun i => if i ∈ D then 1 else 0
  set y : V → ℝ := fun i => 1 / x i
  set a : V → ℝ := fun i => if i ∈ S then (ind i - 4 * x i) / x i else 0
  have ha : ∀ i, -4 ≤ a i := by
    intro i
    simp only [a]
    split_ifs with h
    · have xp : 0 < x i := lt_of_le_of_ne (x0 i) (Ne.symm (xS i h))
      rw [sub_div, mul_div_assoc, div_self (xS i h)]
      have : 0 ≤ ind i / x i := div_nonneg (by simp only [ind]; split_ifs <;> norm_num) xp.le
      linarith
    · norm_num
  have ax : ∀ i, a i * x i = ind i - 4 * x i := by
    intro i
    simp only [a]
    split_ifs with h
    · field_simp [xS i h]
    · have : i ∉ D := fun hi => h (hD hi)
      simp [ind, this, xnS i h]
  have h0 : ∑ i, a i * x i = 0 := by
    simp only [ax, sum_sub_distrib, ← mul_sum, hx.1.2, ind]
    rw [sum_ite_mem, univ_inter, sum_const, hD4]
    norm_num
  have v := second_var h5 hx a ha h0
  -- rewrite each edge term
  have pt : ∀ E ∈ H, (∏ k ∈ E, x k) * ((∑ i ∈ E, a i) ^ 2 - ∑ i ∈ E, a i ^ 2)
      = 2 * ∑ P ∈ (E.filter (· ∈ D)).powersetCard 2, ∏ k ∈ E \ P, x k
        - 32 * ∑ i ∈ E.filter (· ∈ D), ∏ k ∈ E.erase i, x k + 320 * ∏ k ∈ E, x k := by
    intro E hE
    by_cases hES : E ⊆ S
    · set A := E.filter (· ∈ D)
      have aE : ∀ i ∈ E, a i = (if i ∈ D then y i else 0) - 4 := by
        intro i hi
        simp only [a, y, ind, if_pos (hES hi)]
        split_ifs <;> field_simp [xS i (hES hi)] <;> ring
      have s1 : ∑ i ∈ E, a i = ∑ i ∈ A, y i - 20 := by
        rw [sum_congr rfl aE, sum_sub_distrib, sum_const, h5 E hE, ← sum_filter]
        norm_num
        rfl
      have s2 : ∑ i ∈ E, a i ^ 2 = ∑ i ∈ A, y i ^ 2 - 8 * ∑ i ∈ A, y i + 80 := by
        have : ∀ i ∈ E, a i ^ 2 = (if i ∈ D then y i ^ 2 - 8 * y i else 0) + 16 := by
          intro i hi
          rw [aE i hi]
          split_ifs <;> ring
        rw [sum_congr rfl this, sum_add_distrib, sum_const, h5 E hE, ← sum_filter,
          sum_sub_distrib, ← mul_sum]
        norm_num
        rfl
      have nw := (newton A y).2.1
      have e2 : (∏ k ∈ E, x k) * esym A 2 y = ∑ P ∈ A.powersetCard 2, ∏ k ∈ E \ P, x k := by
        unfold esym
        rw [mul_sum]
        apply sum_congr rfl
        intro P hP
        have PA := (mem_powersetCard.mp hP).1
        have PE : P ⊆ E := PA.trans (filter_subset _ _)
        exact prod_inv_cancel PE (fun i hi => xS i (hES (PE hi)))
      have e1 : (∏ k ∈ E, x k) * ∑ i ∈ A, y i = ∑ i ∈ A, ∏ k ∈ E.erase i, x k := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        have iE : i ∈ E := (mem_filter.mp hi).1
        have := prod_inv_cancel (P := {i}) (singleton_subset_iff.mpr iE)
          (fun j hj => by rw [mem_singleton.mp hj]; exact xS i (hES iE))
        rw [prod_singleton] at this
        rw [this, sdiff_singleton_eq_erase]
      rw [s1, s2, ← e2, ← e1]
      linear_combination (-(∏ k ∈ E, x k)) * nw
    · obtain ⟨k, hk, hkS⟩ := not_subset.mp hES
      have kD : k ∉ D := fun h => hkS (hD h)
      have z : ∀ B : Finset V, k ∈ B → ∏ j ∈ B, x j = 0 := fun B hB => prod_eq_zero hB (xnS k hkS)
      rw [z E hk]
      have z1 : ∀ P ∈ (E.filter (· ∈ D)).powersetCard 2, ∏ j ∈ E \ P, x j = 0 := by
        intro P hP
        refine z _ (mem_sdiff.mpr ⟨hk, fun h => kD ?_⟩)
        exact (mem_filter.mp ((mem_powersetCard.mp hP).1 h)).2
      have z2 : ∀ i ∈ E.filter (· ∈ D), ∏ j ∈ E.erase i, x j = 0 := by
        intro i hi
        refine z _ (mem_erase.mpr ⟨fun h => kD (h ▸ (mem_filter.mp hi).2), hk⟩)
      rw [sum_congr rfl z1, sum_congr rfl z2]
      simp
  rw [sum_congr rfl pt, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at v
  -- swap the pair sum
  have sw1 : ∑ E ∈ H, ∑ P ∈ (E.filter (· ∈ D)).powersetCard 2, ∏ k ∈ E \ P, x k
      = ∑ P ∈ D.powersetCard 2, pdeg H x P := by
    unfold pdeg
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro E _
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext P
    simp only [mem_powersetCard, mem_filter, subset_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨fun a ha => (h1 ha).2, h2⟩, fun a ha => (h1 ha).1⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun a ha => ⟨h3 ha, h1 ha⟩, h2⟩
  have sw2 : ∑ E ∈ H, ∑ i ∈ E.filter (· ∈ D), ∏ k ∈ E.erase i, x k
      = ∑ i ∈ D, dpoly H x i := by
    unfold dpoly
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro E _
    rw [sum_ite_mem, sum_ite_mem, inter_comm]
  have st : ∑ i ∈ D, dpoly H x i = 20 * poly H x := by
    rw [sum_congr rfl (fun i hi => (stationary h5 hx).1 i (hD hi)), sum_const, hD4]
    norm_num; ring
  rw [sw1, sw2, st] at v
  have : ∑ E ∈ H, ∏ k ∈ E, x k = poly H x := rfl
  rw [this] at v
  linarith

end CancellativeFive.Weighted
