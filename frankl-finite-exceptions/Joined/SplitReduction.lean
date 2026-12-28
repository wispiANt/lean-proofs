module

public import Joined.Components

@[expose] public section

/-! Reduction of the split coupling to the matched sparse hypergeometric
quantile estimate (§3.1). -/

noncomputable section

namespace Diffuse

def splitGaussianScale (l s a : ℝ) : ℝ :=
  Real.sqrt (a * (1 - a)) * Real.sqrt (s * (l - s) / l)

private theorem splitroot_le {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (hsl : s ≤ l) :
    Real.sqrt (s * (l - s) / l) ≤ Real.sqrt l := by
  apply Real.sqrt_le_sqrt
  apply (div_le_iff₀ hl).mpr
  exact mul_le_mul hsl (by linarith) (by linarith) hl.le

private theorem mul_abs_le_sq (x y : ℝ) : |x| * |y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

/-- The matched Gaussian split scale differs from the target scale by at
most three times the square-root count discrepancy. -/
theorem splitGaussianScale_gap {l s a h : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (hsl : s ≤ l)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (hh : 0 ≤ h) (hh₁ : h ≤ l / 2) :
    |splitGaussianScale l s (h / l) - splitGaussianScale l s a| ≤
      3 * |Real.sqrt h - Real.sqrt (l * a)| := by
  have hp : 0 ≤ h / l := div_nonneg hh hl.le
  have hp₁ : h / l ≤ 1 / 2 := (div_le_iff₀ hl).mpr (by linarith)
  have hfactor : Real.sqrt h - Real.sqrt (l * a) =
      (Real.sqrt (h / l) - Real.sqrt a) * Real.sqrt l := by
    rw [sub_mul, mul_comm (Real.sqrt a), ← Real.sqrt_mul hl.le,
      ← Real.sqrt_mul hp, div_mul_cancel₀ _ hl.ne']
  rw [splitGaussianScale, splitGaussianScale, ← sub_mul, abs_mul, hfactor, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hgap := sqrt_sampling_variance_gap a (h / l) ha hp ha₁ hp₁
  calc
    _ ≤ (3 * |Real.sqrt (h / l) - Real.sqrt a|) * Real.sqrt (s * (l - s) / l) :=
      mul_le_mul_of_nonneg_right hgap (Real.sqrt_nonneg _)
    _ ≤ (3 * |Real.sqrt (h / l) - Real.sqrt a|) * Real.sqrt l :=
      mul_le_mul_of_nonneg_left (splitroot_le hl hs hsl) (by positivity)
    _ = _ := mul_assoc _ _ _

/-- Any uniform bound in the sparse, matched-rate regime yields the
unmatched split estimate. The dense regime uses only the count support. -/
theorem split_coupling_of_matched {l s a h y z C : ℝ} (hl : 0 < l)
    (hs : 0 ≤ s) (hsl : s ≤ l) (ha : 0 ≤ a) (ha₁ : a ≤ 1 / 4)
    (hh : 0 ≤ h) (hhl : h ≤ l) (hy : 0 ≤ y) (hyh : y ≤ h) (hC : 0 ≤ C)
    (hmatched : h ≤ l / 2 →
      |y - h * s / l - splitGaussianScale l s (h / l) * z| ≤ C * (1 + z ^ 2)) :
    |y - h * s / l - splitGaussianScale l s a * z| ≤
      (C + 60) * (1 + z ^ 2 + (Real.sqrt h - Real.sqrt (l * a)) ^ 2) := by
  let T := Real.sqrt h - Real.sqrt (l * a)
  have hT₀ : 0 ≤ T ^ 2 := sq_nonneg _
  have hz₀ : 0 ≤ z ^ 2 := sq_nonneg _
  by_cases hhalf : h ≤ l / 2
  · have hgap := splitGaussianScale_gap hl hs hsl ha (by linarith) hh hhalf
    have hdiff : |(splitGaussianScale l s (h / l) - splitGaussianScale l s a) * z| ≤
        3 * ((T ^ 2 + z ^ 2) / 2) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hgap (abs_nonneg _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_abs_le_sq T z) (by norm_num))
    calc
      _ = |(y - h * s / l - splitGaussianScale l s (h / l) * z) +
          (splitGaussianScale l s (h / l) - splitGaussianScale l s a) * z| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ C * (1 + z ^ 2) + 3 * ((T ^ 2 + z ^ 2) / 2) := add_le_add (hmatched hhalf) hdiff
      _ ≤ _ := by nlinarith [mul_nonneg hC hT₀]
  · have hμ₀ : 0 ≤ h * s / l := by positivity
    have hμ : h * s / l ≤ h := by
      apply (div_le_iff₀ hl).mpr
      exact mul_le_mul_of_nonneg_left hsl hh
    have hdev : |y - h * s / l| ≤ l := abs_le.mpr ⟨by linarith, by linarith⟩
    have haσ : Real.sqrt (a * (1 - a)) ≤ 1 := by
      calc
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
        _ = _ := Real.sqrt_one
    have hscale : splitGaussianScale l s a ≤ Real.sqrt l := by
      unfold splitGaussianScale
      exact (mul_le_mul_of_nonneg_right haσ (Real.sqrt_nonneg _)).trans
        (by rw [one_mul]; exact splitroot_le hl hs hsl)
    have hgauss : |splitGaussianScale l s a * z| ≤ (l + z ^ 2) / 2 := by
      rw [abs_mul, abs_of_nonneg (by unfold splitGaussianScale; positivity)]
      refine (mul_le_mul_of_nonneg_right hscale (abs_nonneg z)).trans ?_
      have hbound := mul_abs_le_sq (Real.sqrt l) z
      rwa [abs_of_nonneg (Real.sqrt_nonneg l), Real.sq_sqrt hl.le] at hbound
    have hsqrt₀ : (2 / 3 : ℝ) * Real.sqrt l ≤ Real.sqrt h := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith [lt_of_not_ge hhalf])
    have hsqrt₁ : Real.sqrt (l * a) ≤ (1 / 2 : ℝ) * Real.sqrt l := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_left ha₁ hl.le]
    have hdiff : Real.sqrt l / 6 ≤ T := by dsimp [T]; linarith
    have hsquare : l ≤ 36 * T ^ 2 := by
      have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt l / 6) hdiff 2
      rw [div_pow, Real.sq_sqrt hl.le] at hsquare
      linarith
    calc
      _ ≤ |y - h * s / l| + |splitGaussianScale l s a * z| := abs_sub _ _
      _ ≤ l + (l + z ^ 2) / 2 := add_le_add hdev hgauss
      _ ≤ _ := by
        change _ ≤ (C + 60) * (1 + z ^ 2 + T ^ 2)
        nlinarith [mul_nonneg hC (show 0 ≤ 1 + z ^ 2 + T ^ 2 by positivity)]

end Diffuse
