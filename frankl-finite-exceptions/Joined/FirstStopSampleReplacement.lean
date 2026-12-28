module

public import Joined.FirstStopSampleMoment
public import Joined.FirstStopSamplingVariance

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Specializing the replacement inequality in §24.3(1) to a sample drawn
uniformly without replacement from the unused inside labels. -/
theorem first_stop_uniform_sample_replacement {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (v : Fin n → ℝ) (hv : ∀ x, v x ∈ Set.Icc 0 1)
    (d : Row n → ℝ) (hd : ∀ X, d X ∈ Set.Icc 0 1) :
    let A := (∑ x, v x)/(n : ℝ)
    let A' (X : Row n) := (∑ x ∈ X, v x)/(k : ℝ)
    A * (𝔼 X ∈ slice n k, d X) ≤ (𝔼 X ∈ slice n k, A' X*d X) +
      Real.sqrt (A * (𝔼 X ∈ slice n k, d X)) / Real.sqrt (k : ℝ) := by
  classical
  intro A A'
  let S := slice n k
  let w (X : Row n) := if X ∈ S then ((S.card : ℝ)⁻¹) else 0
  have hW (F : Row n → ℝ) : (∑ X, w X*F X) = 𝔼 X ∈ S, F X := by
    simp only [w,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
    rw [expect_eq_sum_div_card, div_eq_mul_inv, mul_comm]
  have hA : 0 ≤ A := div_nonneg (sum_nonneg fun _ _ => (hv _).1) (by positivity)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hVar := first_stop_uniform_sample_variance hk hn v hv
  have H := first_stop_replacement_of_sampling_variance w A' d A k hk' hA
    (fun X => by dsimp only [w]; split_ifs <;> positivity) hd
    (by rw [hW]; exact hVar)
  simp_rw [mul_assoc] at H
  rwa [hW,hW] at H

end WindowRanks
