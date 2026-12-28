module

public import FixedProof.GaussianWeightedTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Nonlinear

/-- The cross-row tail with an explicit exponential factor, uniform over all
variances at most Q₀. This preserves the finite error from step 19. -/
theorem gaussian_cross_tail {c δ B H M : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hB : 0 ≤ B) (hH : 0 ≤ H) (hM : 0 ≤ M) :
    ∃ qmax > 0, ∀ {Q₀ ξ μ : ℝ} {v : ℝ≥0}, 0 < Q₀ → Q₀ ≤ qmax →
      (v : ℝ) ≤ Q₀ → |μ| ≤ M * |ξ| →
      (∫ x in {x : ℝ | c * max δ |ξ| ≤ |x - μ|}, Real.exp (B * |x|) ∂gaussianReal μ v) ≤
        2 * Real.exp (-(c ^ 2 * δ ^ 2) / (4 * Q₀)) * Real.exp (-H * |ξ|) := by
  let R := B * (M + c) + H + 1
  have R0 : 0 < R := by dsimp [R]; positivity
  let qmax := min (c * δ / (B + 1)) (c ^ 2 * δ / (4 * R))
  refine ⟨qmax, lt_min (by positivity) (by positivity), ?_⟩
  intro Q₀ ξ μ v hQ hq hv hμ
  let z := max δ |ξ|
  let d := c * z
  have hδz : δ ≤ z := le_max_left _ _
  have hξz : |ξ| ≤ z := le_max_right _ _
  have z0 : 0 < z := hδ.trans_le hδz
  have hBq : Q₀ * (B + 1) ≤ d :=
    ((le_div_iff₀ (by positivity : 0 < B + 1)).mp (hq.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_left hδz hc.le)
  have hB' : B ≤ d / Q₀ := by
    apply (le_div_iff₀ hQ).mpr
    linarith only [hBq, hQ]
  have res := Curved.gaussian_exponential_on_tail (μ := μ) (d := d) hv hB hB'
  have eq : B * |μ| - (d / Q₀ - B) * d + Q₀ * (d / Q₀) ^ 2 / 2 =
      B * (|μ| + d) - d ^ 2 / (2 * Q₀) := by field_simp; ring
  rw [eq] at res
  have hμz : |μ| ≤ M * z := hμ.trans (mul_le_mul_of_nonneg_left hξz hM)
  have hRq : 4 * Q₀ * R ≤ c ^ 2 * z := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * R)).mp
      (hq.trans (min_le_right _ _))
    linarith only [h, mul_le_mul_of_nonneg_left hδz (sq_nonneg c)]
  have hRz : R * z ≤ d ^ 2 / (4 * Q₀) := by
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [d]
    nlinarith only [mul_le_mul_of_nonneg_right hRq z0.le]
  have hδsq : c ^ 2 * δ ^ 2 / (4 * Q₀) ≤ d ^ 2 / (4 * Q₀) := by
    dsimp [d]
    rw [mul_pow]
    gcongr
  have ex : B * (|μ| + d) - d ^ 2 / (2 * Q₀) ≤
      -(c ^ 2 * δ ^ 2) / (4 * Q₀) + -H * |ξ| := by
    rw [show d ^ 2 / (2 * Q₀) = d ^ 2 / (4 * Q₀) + d ^ 2 / (4 * Q₀) by ring]
    have h1 : B * (|μ| + d) ≤ B * (M + c) * z := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hB
      rw [add_mul]
      exact add_le_add_left hμz _
    have h2 : B * (M + c) * z + H * |ξ| ≤ R * z := by
      dsimp only [R]
      rw [add_mul, add_mul, one_mul]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left hξz hH) _).trans
        (le_add_of_nonneg_right z0.le)
    have h3 : B * (|μ| + d) + H * |ξ| ≤ d ^ 2 / (4 * Q₀) :=
      ((add_le_add_left h1 _).trans h2).trans hRz
    rw [neg_div]
    linarith only [h3, hδsq]
  refine res.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ex) (by norm_num)

end Nonlinear
