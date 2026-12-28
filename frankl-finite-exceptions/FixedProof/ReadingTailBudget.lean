module

public import FixedProof.UniformCharge

@[expose] public section

namespace Nonlinear

/-- At fixed positive clipping parameter the Gaussian cross error can
be made uniformly small by making the original score energy small. -/
theorem readingTail_le_energy {r : ℕ} {C₀ α δ Q₀ : ℝ}
    (hQ : 0 ≤ Q₀) (hgap : α < (r : ℝ) - 1) (hr : 2 ≤ r) (hδ : 0 < δ) :
    0 ≤ readingTail r C₀ α δ Q₀ ∧
      readingTail r C₀ α δ Q₀ ≤
        (16 * ((r : ℝ) - 1) ^ 2 * Real.exp (3 * C₀) /
          ((1 - α / ((r : ℝ) - 1)) ^ 2 * δ ^ 2)) * Q₀ := by
  let b := (r : ℝ) - 1
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have b0 : 0 < b := by dsimp [b]; linarith
  let a := (1 - α / b) ^ 2 * δ ^ 2
  have ag : 0 < 1 - α / b := sub_pos.mpr ((div_lt_one b0).mpr hgap)
  have a0 : 0 < a := by dsimp [a]; positivity
  unfold readingTail
  split_ifs with hz
  · rw [hz, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · have Q0 : 0 < Q₀ := lt_of_le_of_ne hQ (Ne.symm hz)
    have he : Real.exp (-(a / (4 * Q₀))) ≤ 4 * Q₀ / a := by
      have q := Real.add_one_le_exp (a / (4 * Q₀))
      have q' : a / (4 * Q₀) ≤ Real.exp (a / (4 * Q₀)) := by linarith
      rw [Real.exp_neg]
      have z := inv_le_inv₀ (Real.exp_pos (a / (4 * Q₀)))
        (show 0 < a / (4 * Q₀) by positivity)
      exact (z.mpr q').trans_eq (by rw [inv_div])
    change 0 ≤ 4 * b ^ 2 * Real.exp (3 * C₀) * Real.exp (-a / (4 * Q₀)) ∧ _
    refine ⟨by positivity, ?_⟩
    rw [neg_div]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by dsimp [a, b]; ring)

end Nonlinear
