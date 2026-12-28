module

public import Mathlib.Tactic
public import Joined.PairDefinitions

@[expose] public section

open Finset

namespace Window.Pairs
noncomputable section

/-- For the second test in §31.4a, centering the square vector gives
a centered test bounded by the coefficient bound squared. Its
square sum is at most that bound times the original square sum. -/
theorem designation_centered_square {α : Type*} (M : Finset α) (c : α → ℝ)
    (L : ℝ) (_hL : 0 ≤ L) (hc : ∀ x ∈ M, |c x| ≤ L) :
    let z := fun x => c x ^ 2 - labelAverage M (fun y => c y ^ 2)
    (∑ x ∈ M, z x) = 0 ∧
    (∀ x ∈ M, |z x| ≤ L ^ 2) ∧
    (∑ x ∈ M, z x ^ 2) ≤ L ^ 2 * ∑ x ∈ M, c x ^ 2 := by
  let u := labelAverage M (fun y => c y ^ 2)
  let z (x : α) := c x ^ 2 - u
  change (∑ x ∈ M, z x) = 0 ∧ (∀ x ∈ M, |z x| ≤ L ^ 2) ∧ _
  rcases M.eq_empty_or_nonempty with rfl | hM
  · simp
  have hcard : 0 < (M.card : ℝ) := by exact_mod_cast card_pos.mpr hM
  have hsq (x : α) (hx : x ∈ M) : c x ^ 2 ≤ L ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc x hx) (2 : ℕ)
  have hu : 0 ≤ u ∧ u ≤ L ^ 2 := by
    unfold u labelAverage
    refine ⟨by positivity, ?_⟩
    apply (div_le_iff₀ hcard).2
    simpa only [sum_const, nsmul_eq_mul, mul_comm] using sum_le_sum hsq
  have hSu : (∑ x ∈ M, c x ^ 2) = (M.card : ℝ) * u := by
    unfold u labelAverage
    rw [mul_div_cancel₀ _ hcard.ne']
  refine ⟨?_, fun x hx => abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [z, sum_sub_distrib, sum_const, nsmul_eq_mul, hSu, sub_self]
  · change -(L ^ 2) ≤ c x ^ 2 - u
    linarith [sq_nonneg (c x), hu.2]
  · change c x ^ 2 - u ≤ L ^ 2
    linarith [hsq x hx, hu.1]
  · calc
      _ ≤ ∑ x ∈ M, (c x ^ 2) ^ 2 := by
        have he (x : α) : z x ^ 2 = (c x ^ 2) ^ 2 - 2 * u * c x ^ 2 + u ^ 2 := by
          dsimp [z]; ring
        change (∑ x ∈ M, z x ^ 2) ≤ ∑ x ∈ M, (c x ^ 2) ^ 2
        simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        rw [hSu]
        nlinarith [mul_nonneg hcard.le (sq_nonneg u)]
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun x hx => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hsq x hx) (sq_nonneg (c x))

end
end Window.Pairs
