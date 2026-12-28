module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! The union of the endpoint failure events in §3.2. -/

open Finset

namespace Diffuse

private theorem endpoint_weight_sum (n : ℕ) :
    (∑ i ∈ range n, (1 : ℝ) / (2 + (i : ℝ))^2) ≤ 1 := by
  let f (i : ℕ) := (1 : ℝ) / (i+1)
  have hstep (i : ℕ) : 1 / (2+(i : ℝ))^2 ≤ f i - f (i+1) := by
    have hp : 0 < (i : ℝ) + 1 := by positivity
    have hq : 0 < (i : ℝ) + 2 := by positivity
    have he : f i - f (i+1) = 1 / (((i : ℝ)+1)*((i : ℝ)+2)) := by
      dsimp [f]
      push_cast
      field_simp
      ring
    rw [he]
    apply one_div_le_one_div_of_le (mul_pos hp hq)
    nlinarith [mul_nonneg (show 0 ≤ (i : ℝ)+2 by positivity) (by norm_num : (0 : ℝ) ≤ 1)]
  refine (sum_le_sum fun i _ => hstep i).trans ?_
  have hsum : (∑ i ∈ range n, (f i - f (i+1))) = f 0 - f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hsum, show f 0 = 1 by norm_num [f]]
  exact sub_le_self _ (by dsimp [f]; positivity)

/-- Spacing by at least one terminal scale yields a uniform total
endpoint error weight, even when the number of endpoints diverges. -/
theorem bridge_endpoint_weights (M r n : ℕ) (j : ℕ → ℕ) (hr : 0 < r)
    (hleft : ∀ i ≤ n, r*i ≤ j i)
    (hright : ∀ i ≤ n, r*(n-i) ≤ M-j i) :
    (∑ i ∈ range (n+1), (1 : ℝ) / (2 + (min (j i) (M-j i) : ℕ) / (r : ℝ))^2) ≤ 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hp (i : ℕ) (hi : i ∈ range (n+1)) :
      (1 : ℝ) / (2 + (min (j i) (M-j i) : ℕ) / (r : ℝ))^2 ≤
      1 / (2 + (i : ℝ))^2 + 1 / (2 + ((n-i : ℕ) : ℝ))^2 := by
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Nat.cast_min, ← min_div_div_right hr'.le]
    rcases min_cases ((j i : ℝ)/(r : ℝ)) (((M-j i : ℕ) : ℝ)/(r : ℝ)) with ⟨he,_⟩ | ⟨he,_⟩
    · rw [he]
      refine (one_div_le_one_div_of_le (by positivity) ?_).trans (le_add_of_nonneg_right (by positivity))
      have h := (le_div_iff₀ hr').mpr (by exact_mod_cast (mul_comm r i ▸ hleft i hi') : (i : ℝ)*r ≤ j i)
      exact pow_le_pow_left₀ (by positivity) (add_le_add_right h 2) _
    · rw [he]
      refine (one_div_le_one_div_of_le (by positivity) ?_).trans (le_add_of_nonneg_left (by positivity))
      have h := (le_div_iff₀ hr').mpr (by
        exact_mod_cast (mul_comm r (n-i) ▸ hright i hi') : ((n-i : ℕ) : ℝ)*r ≤ ((M-j i : ℕ) : ℝ))
      exact pow_le_pow_left₀ (by positivity) (add_le_add_right h 2) _
  refine (sum_le_sum hp).trans ?_
  rw [sum_add_distrib]
  have he := Finset.sum_range_reflect (fun i : ℕ => (1 : ℝ) / (2 + (i : ℝ))^2) (n+1)
  simp only [Nat.add_sub_cancel] at he
  rw [he]
  linarith [endpoint_weight_sum (n+1)]

end Diffuse
