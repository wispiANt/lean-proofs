module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Joined.WindowMerge.Orientation

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

theorem pair_sum_erase {α : Type*} [DecidableEq α] (f : α → α → ℝ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0)
    (U : Finset α) {a : α} (ha : a ∈ U) :
    (∑ i ∈ U.erase a, ∑ j ∈ U.erase a, f i j) =
      (∑ i ∈ U, ∑ j ∈ U, f i j) - 2*(∑ j ∈ U, f a j) := by
  have h₁ := Finset.sum_erase_add U (fun i => ∑ j ∈ U, f i j) ha
  have h₂ (i : α) := Finset.sum_erase_add U (f i) ha
  have h₃ : (∑ i ∈ U.erase a, ∑ j ∈ U, f i j) =
      (∑ i ∈ U.erase a, ∑ j ∈ U.erase a, f i j) + ∑ i ∈ U.erase a, f a i := by
    simp_rw [← h₂, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hsym i a)
  have h₄ := h₂ a
  rw [hdiag, add_zero] at h₄
  linarith

/-- The exact quadratic cross term for two ordered, disjoint pairs.
Center the pair kernel off the diagonal and set its diagonal entries to zero. -/
theorem disjoint_pair_cross_sum {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α → ℝ) (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0)
    (hcenter : ∑ i, ∑ j, f i j = 0) :
    (∑ i, ∑ j ∈ Finset.univ.erase i,
      f i j * (∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ w ∈ (Finset.univ.erase i).erase j, f k w)) =
      2*(∑ i, ∑ j, (f i j)^2) - 4*(∑ i, (∑ j, f i j)^2) := by
  let row (i : α) := ∑ j, f i j
  have hE (i j : α) (hij : j ≠ i) :
      (∑ k ∈ (Finset.univ.erase i).erase j, ∑ w ∈ (Finset.univ.erase i).erase j, f k w) =
        -2*row i - 2*row j+2*f i j := by
    rw [pair_sum_erase f hsym hdiag _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩),
      pair_sum_erase f hsym hdiag _ (Finset.mem_univ i), hcenter]
    have H := Finset.sum_erase_add Finset.univ (f j) (Finset.mem_univ i)
    dsimp [row]
    rw [hsym j i] at H
    linarith
  have htot : (∑ i, ∑ j ∈ Finset.univ.erase i,
      f i j * (∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ w ∈ (Finset.univ.erase i).erase j, f k w)) =
      ∑ i, ∑ j, f i j * (-2*row i-2*row j+2*f i j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_erase_add Finset.univ
      (fun j => f i j * (-2*row i-2*row j+2*f i j)) (Finset.mem_univ i),
      hdiag i, zero_mul, add_zero]
    exact Finset.sum_congr rfl (fun j hj => by rw [hE i j (Finset.mem_erase.mp hj).1])
  have hrow : (∑ i, ∑ j, f i j * row i) = ∑ i, (row i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← pow_two]
  have hcol : (∑ i, ∑ j, f i j * row j) = ∑ i, (row i)^2 := by
    rw [Finset.sum_comm]
    simpa only [hsym] using hrow
  have hsplit :
      (∑ i, ∑ j, f i j * (-2*row i-2*row j+2*f i j)) =
        (-2)*(∑ i, ∑ j, f i j * row i) - 2*(∑ i, ∑ j, f i j * row j) +
          2*(∑ i, ∑ j, (f i j)^2) := by
    calc
      _ = ∑ i, ∑ j, ((-2)*(f i j * row i) - 2*(f i j * row j) + 2*(f i j)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [htot, hsplit, hrow, hcol]
  ring

/-- The covariance term for two disjoint pairs is at most twice the
square-kernel sum before division by the number of ordered placements. -/
theorem disjoint_pair_cross_upper {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α → ℝ) (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0)
    (hcenter : ∑ i, ∑ j, f i j = 0) :
    (∑ i, ∑ j ∈ Finset.univ.erase i,
      f i j * (∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ w ∈ (Finset.univ.erase i).erase j, f k w)) ≤
      2*(∑ i, ∑ j, (f i j)^2) := by
  rw [disjoint_pair_cross_sum f hsym hdiag hcenter]
  exact sub_le_self _ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The covariance of the centered scores of two pairs sampled without
replacement is at most twice the single-pair second moment divided by the
number of placements still available for the second pair. -/
theorem disjoint_pair_covariance_bound {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α → ℝ) (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0)
    (hcenter : ∑ i, ∑ j, f i j = 0) (hN : 4 ≤ Fintype.card α) :
    (let N : ℝ := Fintype.card α
     (∑ i, ∑ j ∈ Finset.univ.erase i,
       f i j * (∑ k ∈ (Finset.univ.erase i).erase j,
         ∑ w ∈ (Finset.univ.erase i).erase j, f k w)) / (N*(N-1)*(N-2)*(N-3))) ≤
    (let N : ℝ := Fintype.card α
     2*((∑ i, ∑ j, (f i j)^2)/(N*(N-1)))/((N-2)*(N-3))) := by
  dsimp only
  let N : ℝ := Fintype.card α
  have h : 4 ≤ N := by
    dsimp [N]
    exact_mod_cast hN
  have h0 : 0 < N*(N-1)*(N-2)*(N-3) := by
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  change _ / (N*(N-1)*(N-2)*(N-3)) ≤ 2*(_/(N*(N-1)))/((N-2)*(N-3))
  rw [← mul_div_assoc, div_div, ← mul_assoc]
  exact div_le_div_of_nonneg_right (disjoint_pair_cross_upper f hsym hdiag hcenter) h0.le

end
end WindowMerge
