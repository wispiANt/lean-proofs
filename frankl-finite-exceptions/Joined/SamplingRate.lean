module

public import Joined.Components

@[expose] public section

/-! Comparing the type-dependent middle sampling rate with the full rate
in §6.1(c). -/

namespace Diffuse

/-- A type with at most `4B` end points changes the sampling fraction
by at most `8Bp/d` when the two ends occupy at most half the population. -/
theorem middle_sampling_rate_error {n d r B i : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hr : 0 < r) (hB : 0 ≤ B) (hi : 0 ≤ i) (hi₄ : i ≤ 4 * B)
    (hp : d / n ≤ 2 / r) (hends : 2 * B * r ≤ n / 2) :
    |(d - i) / (n - 2 * B * r) - d / n| ≤ 8 * B / n := by
  let p := d / n
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  have hm : 0 < n - 2 * B * r := by linarith
  have hBp : 2 * B * r * p ≤ 4 * B := by
    have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * B * r by positivity)
    change _ ≤ _ at h
    have he : 2 * B * r * (2 / r) = 4 * B := by field_simp; ring
    rwa [he] at h
  have hdiff : |2 * B * r * p - i| ≤ 4 * B := by
    have h₀ : 0 ≤ 2 * B * r * p := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : (d - i) / (n - 2 * B * r) - p =
      (2 * B * r * p - i) / (n - 2 * B * r) := by
    dsimp [p]
    field_simp
    ring
  change |(d - i) / (n - 2 * B * r) - p| ≤ _
  rw [he, abs_div, abs_of_pos hm]
  refine (div_le_div_of_nonneg_right hdiff hm.le).trans ?_
  rw [div_le_div_iff₀ hm hn]
  nlinarith [mul_nonneg hB (show 0 ≤ n - 4 * B * r by linarith)]

/-- The factor multiplying the Gaussian bridge changes proportionally
to the relative change in sampling fraction. -/
theorem sampling_scale_ratio_error {a p : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (hp : 0 < p) (hp₁ : p ≤ 1 / 2) :
    |Real.sqrt (a * (1 - a)) / Real.sqrt (p * (1 - p)) - 1| ≤
      2 * |a - p| / p := by
  let A := Real.sqrt (a * (1 - a))
  let P := Real.sqrt (p * (1 - p))
  have hpv : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hP : 0 < P := Real.sqrt_pos.mpr hpv
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hP₂ : P ^ 2 = p * (1 - p) := Real.sq_sqrt hpv.le
  have hA₂ : A ^ 2 = a * (1 - a) := Real.sq_sqrt (mul_nonneg ha (by linarith))
  have he : (A - P) * (A + P) = (a - p) * (1 - (a + p)) := by
    nlinarith
  have hnum : |A - P| * (A + P) ≤ |a - p| := by
    rw [← abs_of_nonneg (add_nonneg hA hP.le), ← abs_mul, he, abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnum' : |A - P| * P ≤ |a - p| :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (abs_nonneg _)).trans hnum
  change |A / P - 1| ≤ _
  rw [show A / P - 1 = (A - P) / P by field_simp [hP.ne'], abs_div, abs_of_pos hP]
  refine (div_le_iff₀ hP).mpr ?_
  apply (mul_le_mul_iff_left₀ hP).mp
  rw [mul_assoc, ← pow_two, hP₂]
  have hrel : |a - p| ≤ (2 * |a - p| / p) * (p * (1 - p)) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
    nlinarith [mul_nonneg (abs_nonneg (a - p)) (show 0 ≤ 1 / 2 - p by linarith)]
  exact hnum'.trans hrel

end Diffuse
