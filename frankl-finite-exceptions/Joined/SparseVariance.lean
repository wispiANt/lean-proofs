module

public import Joined.SparseAtoms

@[expose] public section

/-! Matched split variance and the support-only regimes in Lemma 3.1. -/

namespace Diffuse

theorem split_matched_variance_bounds (l s h : ℝ) (hl : 0 < l) (hh : 0 ≤ h)
    (hhl : h ≤ l/2) (hs₁ : l/3 ≤ s) (hs₂ : s ≤ 2*l/3) :
    h / 20 ≤ splitMatchedVariance l s h ∧ splitMatchedVariance l s h ≤ h := by
  have hleft : l / 2 ≤ l - h := by linarith
  have hright : l / 3 ≤ l - s := by linarith
  have h₁ : l / 3 * (l / 3) ≤ s * (l - s) :=
    mul_le_mul hs₁ hright (by positivity) (by linarith)
  have h₂ : l / 2 * (l / 3 * (l / 3)) ≤ (l - h) * (s * (l - s)) :=
    mul_le_mul hleft h₁ (by positivity) (by linarith)
  have h₃ : (l - h) * (s * (l - s)) ≤ l * (l * l) := by
    refine mul_le_mul (by linarith) (mul_le_mul (by linarith) (by linarith) ?_ hl.le) ?_ hl.le
    · linarith
    · exact mul_nonneg (by linarith) (by linarith)
  have hlo := mul_le_mul_of_nonneg_left h₂ hh
  have hup := mul_le_mul_of_nonneg_left h₃ hh
  unfold splitMatchedVariance
  constructor
  · apply (le_div_iff₀ (pow_pos hl _)).mpr
    nlinarith [mul_nonneg hh (pow_nonneg hl.le 3)]
  · apply (div_le_iff₀ (pow_pos hl _)).mpr
    nlinarith

/-- A bounded count, or a Gaussian parameter already of square-root count
size, admits the matched comparison directly from the support. -/
theorem split_matched_trivial (Y μ h v H z : ℝ)
    (hY : 0 ≤ Y ∧ Y ≤ h) (hμ : 0 ≤ μ ∧ μ ≤ h) (hv : v ≤ h) (hH : 1 ≤ H)
    (hs : h ≤ H ∨ h ≤ H * z ^ 2) :
    |Y - μ - Real.sqrt v * z| ≤ 2 * H * (1 + z ^ 2) := by
  have hh : 0 ≤ h := hY.1.trans hY.2
  have hYμ : |Y - μ| ≤ h := abs_le.mpr ⟨by linarith [hY.1, hμ.2], by linarith [hY.2,hμ.1]⟩
  have hsqrt : Real.sqrt v ≤ Real.sqrt h := Real.sqrt_le_sqrt hv
  have hp : |Real.sqrt v * z| ≤ (h + z ^ 2)/2 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_right hsqrt (abs_nonneg z)).trans ?_
    nlinarith [sq_nonneg (Real.sqrt h - |z|), Real.sq_sqrt hh, sq_abs z]
  have htotal : h ≤ H * (1 + z ^ 2) := by
    rcases hs with hs | hs
    · nlinarith [mul_nonneg (show 0 ≤ H by linarith) (sq_nonneg z)]
    · nlinarith
  have htotal' : z ^ 2 ≤ H * (1 + z ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg z)]
  exact (abs_sub _ _).trans (by linarith)

end Diffuse
