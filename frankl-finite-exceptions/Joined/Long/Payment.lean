module

public import Joined.Long.Contrast

@[expose] public section

/-! §33.2, order of the constants. The spare factor between (α) and (β) pays
for the relative losses, with κ chosen before δ and the variance v. -/

namespace WindowLong

/-- κ can be chosen from the constants of the Gaussian weights alone, uniformly in the
score and in `c_* ≥ c₀`. -/
theorem kappa_choice {C c' C' c₀ : ℝ} (hC : 0 < C) (hc' : 0 < c') (hc₀ : 0 < c₀) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → ∀ c : ℝ, c₀ ≤ c → ∀ x : ℝ,
      C * κ * Real.exp (-(3 * c * x^2 / 2)) ≤ c' / 2 * Real.exp (-(C' * (1 + |x|))) := by
  set D := C' + C'^2 / (6 * c₀) with hD
  refine ⟨c' / (2 * C) * Real.exp (-D), by positivity, fun κ hκ hκ' c hc x => ?_⟩
  have key : -D + -(3 * c * x^2 / 2) ≤ -(C' * (1 + |x|)) := by
    have h1 : 0 ≤ (C' - 3 * c₀ * |x|)^2 / (6 * c₀) := by positivity
    have h2 : (C' - 3 * c₀ * |x|)^2 / (6 * c₀) =
        C'^2 / (6 * c₀) - C' * |x| + 3 * c₀ * |x|^2 / 2 := by field_simp; ring
    have h3 := mul_le_mul_of_nonneg_right hc (sq_nonneg |x|)
    rw [← sq_abs x, hD]
    linarith
  calc _ ≤ C * (c' / (2 * C) * Real.exp (-D)) * Real.exp (-(3 * c * x^2 / 2)) := by gcongr
    _ = c' / 2 * Real.exp (-D + -(3 * c * x^2 / 2)) := by rw [Real.exp_add]; field_simp
    _ ≤ _ := by gcongr

/-- If the relative loss `ρ` is at most `7/16` of the margin, the positive part of the
remainder is paid by the correction of the sum `u + w` and a square of the other error. -/
theorem positive_part_paid {c x A u w ρ : ℝ} (hc : 0 < c) (hA : 2 * c * (|x| + 1) ≤ A)
    (hu : |u| ≤ 1) (hρ : ρ ≤ 7 / 16 * Real.exp (-(A / 2))) (hρ' : ρ ≤ 1) :
    max (taylorRest c x u) 0 ≤ gauss c x *
      ((1 - ρ) * (expPrim A (u + w)) + (1 - ρ) * (8 * A * Real.exp (7 / 2 * A) * w^2)) := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  set m := Real.exp (-(A / 2)) with hm
  have hm0 : 0 < m := Real.exp_pos _
  have hm1 : m ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hχ : 0 ≤ expPrim A u := le_trans (by positivity) (expPrim_lower hA0 hu)
  have h1 := contrast_alpha hc hA hu
  have h2 := mul_le_mul_of_nonneg_left (contrast_beta (w := w) hA0 hu) (sub_nonneg.mpr hρ')
  have h3 : (1 - m / 2) * expPrim A u ≤ (1 - ρ) * ((1 - m / 16) * expPrim A u) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hχ
    nlinarith only [mul_le_mul_of_nonneg_right hρ (by linarith : 0 ≤ 1 - m / 16), hm0, hm1,
      mul_nonneg hm0.le hm0.le]
  have h4 : 0 ≤ (1 - m / 2) * expPrim A u := mul_nonneg (by linarith) hχ
  have h5 : (1 - m / 2) * expPrim A u ≤ (1 - ρ) * (expPrim A (u + w)) +
      (1 - ρ) * (8 * A * Real.exp (7 / 2 * A) * w^2) := by linarith
  refine max_le (h1.trans (mul_le_mul_of_nonneg_left h5 (gauss_pos c x).le))
    (mul_nonneg (gauss_pos c x).le (h4.trans h5))

end WindowLong
