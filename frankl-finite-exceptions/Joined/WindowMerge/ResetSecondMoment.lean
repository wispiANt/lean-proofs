module

public import Joined.WindowMerge.PoolSquareBound

@[expose] public section

open scoped BigOperators NNReal

namespace WindowMerge

/-- The retained-count distribution has mean squared deviation at most the
uncut Poisson variance when both are centered at the original mean. -/
theorem reset_count_centered_second_moment (l : ℝ) (hl : 0 ≤ l) :
    (∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n * ((n.val : ℝ)-l)^2) ≤ l := by
  let L := ⌊l+l⌋₊+1
  let F (n : ℕ) := ((n : ℝ)-l)^2
  let G (n : ℕ) := if (n : ℝ) ≤ 2*l then poissonMass l n*(F n-F 0) else 0
  have hc (n : ℕ) : n < L ↔ (n : ℝ) ≤ 2*l := by
    rw [← Nat.le_floor_iff (by positivity : 0 ≤ 2*l)]
    dsimp [L]
    rw [two_mul]
    omega
  have hz (n : ℕ) (hn : n ∉ Finset.range L) : G n = 0 := by
    have H : ¬(n : ℝ) ≤ 2*l := fun h => hn (Finset.mem_range.mpr ((hc n).mpr h))
    exact ite_eq_right H
  have hsG : Summable G := summable_of_ne_finset_zero hz
  have htotal : HasSum (poissonMass l) 1 := by
    exact ProbabilityTheory.hasSum_one_poissonMeasure (⟨l, hl⟩ : ℝ≥0)
  have hid (n : ℕ) : G n + F 0*poissonMass l n =
      ((if (n : ℝ) ≤ 2*l then (n : ℝ) else 0)-l)^2*poissonMass l n := by
    by_cases h : (n : ℝ) ≤ 2*l <;> simp [G, F, h] <;> ring
  have ht : (∑' n, G n) + F 0 ≤ l := by
    have H := poisson_reset_centered_second_moment l hl
    simp_rw [← hid] at H
    rw [hsG.tsum_add (htotal.mul_left (F 0)).summable, (htotal.mul_left (F 0)).tsum_eq, mul_one] at H
    exact H
  change (∑ n : Fin L, resetCountMass l n * F n.val) ≤ l
  rw [reset_count_expectation]
  have hsum : (∑ n ∈ Finset.range L, poissonMass l n*(F n-F 0)) = ∑' n, G n := by
    rw [tsum_eq_sum hz]
    apply Finset.sum_congr rfl
    intro n hn
    exact (ite_eq_left ((hc n).mp (Finset.mem_range.mp hn))).symm
  change F 0 + (∑ n ∈ Finset.range L, poissonMass l n*(F n-F 0)) ≤ l
  rw [hsum, add_comm]
  exact ht

/-- Averaging a quadratic bound over the reset-Poisson count retains the
constant term and charges at most l for the squared count error. -/
theorem reset_count_average_quadratic (l A B : ℝ) (hl : 0 ≤ l) (hB : 0 ≤ B)
    (F : Fin (⌊l+l⌋₊+1) → ℝ)
    (hF : ∀ n, F n ≤ A+B*((n.val : ℝ)-l)^2) :
    (∑ n, resetCountMass l n*F n) ≤ A+B*l := by
  have hn := reset_count_mass_sum l
  have hv := reset_count_centered_second_moment l hl
  calc
    _ ≤ ∑ n, resetCountMass l n * (A+B*((n.val : ℝ)-l)^2) :=
      Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hF n) (reset_count_mass_nonneg l hl n)
    _ = A+B*(∑ n, resetCountMass l n*((n.val : ℝ)-l)^2) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h (n : Fin (⌊l+l⌋₊+1)) :
          resetCountMass l n * (B * ((n.val : ℝ)-l)^2) =
          B * (resetCountMass l n * ((n.val : ℝ)-l)^2) := by ring
      simp only [h, ← Finset.mul_sum, hn, one_mul]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hv hB]

end WindowMerge
