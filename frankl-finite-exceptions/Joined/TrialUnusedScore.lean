module

public import Joined.LastTools.Moments

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Window.Pairs

/-- In the outside part the entering free label is uniform among the
unused labels. Its conditional mean is the negative of the union
score divided by the unused population size. The uniform union
sampling variance then gives this exact L² value. -/
theorem trial_unused_mean_square {α : Type*} [DecidableEq α]
    (M : Finset α) (k : ℕ) (hk : k < M.card) (c : α → ℝ)
    (hc : ∑ x ∈ M, c x = 0) :
    smean M k (fun X => (𝔼 y ∈ M \ X, c y) ^ 2) =
      ((k : ℝ) * (M.card - k) / (M.card * (M.card - 1))) *
        (∑ x ∈ M, c x ^ 2) / ((M.card : ℝ) - k) ^ 2 := by
  let d : ℝ := (M.card : ℝ) - k
  have he :
      smean M k (fun X => (𝔼 y ∈ M \ X, c y) ^ 2) =
        d⁻¹ ^ 2 * smean M k (fun X => (∑ x ∈ X, c x) ^ 2) := by
    rw [← smean_mul_left]
    apply smean_congr
    intro X hXM hcard
    have hsum : (∑ y ∈ M \ X, c y) = -(∑ x ∈ X, c x) := by
      have ht := sum_sdiff hXM (f := c)
      linarith only [ht, hc]
    rw [expect_eq_sum_div_card, hsum, card_sdiff_of_subset hXM, hcard,
      Nat.cast_sub hk.le, neg_div, neg_sq, div_eq_mul_inv, mul_pow]
    dsimp [d]
    ring
  rw [he, smean_sq hk.le hc]
  simp only [d, div_eq_mul_inv, inv_pow]
  ring

end Window.Pairs
