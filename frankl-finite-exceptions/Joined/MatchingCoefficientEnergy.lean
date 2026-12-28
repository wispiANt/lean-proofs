module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- A matching counts each coefficient at most once. The phase
weights are bounded by one and their sum is bounded by the
coefficient energy divided by the square noise scale. -/
theorem matching_phase_weights_of_coefficients {α I : Type*} [Fintype α] [Fintype I]
    (label : I × Bool ↪ α) (c : α → ℝ) (S : ℝ) (hS : 1 ≤ S) :
    let q (i : I) :=
      let d := c (label (i,false))-c (label (i,true))
      (d-(round d : ℤ))^2/S^2
    (∀ i, q i ∈ Set.Icc 0 1) ∧ (∑ i, q i) ≤ 2*(∑ x, (c x)^2)/S^2 := by
  classical
  intro q
  have hP : 0 < S^2 := sq_pos_of_pos (by linarith)
  have hDist (d : ℝ) : (d-(round d : ℤ))^2 ≤ d^2 := by
    rw [← sq_abs, ← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using (round_le d 0)) 2
  constructor
  · intro i
    let d := c (label (i,false))-c (label (i,true))
    change 0 ≤ (d-(round d : ℤ))^2/S^2 ∧ (d-(round d : ℤ))^2/S^2 ≤ 1
    refine ⟨by positivity,(div_le_iff₀ hP).mpr ?_⟩
    have hr := abs_sub_round d
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at h₁
    nlinarith only [h₁,sq_nonneg (S-1),hS]
  · have hImg : (∑ i, ((c (label (i,false)))^2+(c (label (i,true)))^2)) ≤ ∑ x, (c x)^2 := by
      calc
        _ = ∑ v : I × Bool, (c (label v))^2 := by
          rw [← univ_product_univ,sum_product]
          simp only [Fintype.sum_bool,add_comm]
        _ = ∑ x ∈ univ.map label, (c x)^2 := (sum_map univ label (fun x => (c x)^2)).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    calc
      _ ≤ ∑ i, (2*((c (label (i,false)))^2+(c (label (i,true)))^2))/S^2 := by
        apply sum_le_sum
        intro i _
        apply div_le_div_of_nonneg_right _ hP.le
        refine (hDist _).trans ?_
        nlinarith [sq_nonneg (c (label (i,false))+c (label (i,true)))]
      _ = 2*(∑ i, ((c (label (i,false)))^2+(c (label (i,true)))^2))/S^2 := by
        rw [← sum_div,← mul_sum]
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hImg (by norm_num)) hP.le

end WindowRanks
