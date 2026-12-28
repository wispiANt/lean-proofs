module

public import FixedProof.LastTools.Order

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace LastTools

/-- The square moment of the maximum score on a short interval of a
uniform order has the linear variance factor needed for the R62
remainder. This uses the exact second moment of the last prefix. -/
theorem expect_max_prefix_sq {α : Type*} [Fintype α] {c : α → ℝ}
    (center : ∑ x, c x = 0) {q : ℝ} (hq : 0 < q) {i : ℕ}
    (hi : (i : ℝ) ≤ (1 - q) * Fintype.card α) (hN : 1 < Fintype.card α) :
    (𝔼 e : Ord α, runMax (fun j e => |∑ x ∈ pre e j, c x|) i e ^ (2 : ℕ)) ≤
      (2 / q) ^ 2 * ((i : ℝ) / Fintype.card α * ∑ x, c x ^ 2) := by
  classical
  let N := (Fintype.card α : ℝ)
  have N1 : 1 < N := by dsimp [N]; exact_mod_cast hN
  have N0 : 0 < N := by linarith only [N1]
  have iN : i ≤ Fintype.card α := by
    exact_mod_cast (hi.trans (mul_le_of_le_one_left N0.le (by linarith only [hq])))
  have h := expect_max_prefix center hq hi (s := 2) le_rfl
  simp only [Real.rpow_two, sq_abs] at h
  rw [smean_sq (by rwa [card_univ]) center, card_univ] at h
  rcases Nat.eq_zero_or_pos i with rfl | hip
  · simpa using h
  have coeff : (i : ℝ) * (N - i) / (N * (N - 1)) ≤ i / N := by
    have i1 : (1 : ℝ) ≤ i := by exact_mod_cast hip
    rw [div_le_div_iff₀ (mul_pos N0 (by linarith)) N0]
    nlinarith only [mul_le_mul_of_nonneg_left (show N - i ≤ N - 1 by linarith only [i1])
      (show 0 ≤ (i : ℝ) * N by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right coeff (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))

end LastTools
