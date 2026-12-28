module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted
public import Joined.ExponentEnvelope

@[expose] public section

/-! Differentiation of the tilted tail mass in §5.1, Step 4. -/

open Set MeasureTheory ProbabilityTheory

noncomputable section

namespace Diffuse

def tiltedTailMass (μ : Measure ℝ) (b t : ℝ) : ℝ :=
  mgf id (μ.restrict (Iic b)) t / mgf id μ t

private theorem jumpLaw_exp_interior {κ μ : Measure ℝ} (hμ : IsJumpLaw κ μ)
    (A : Set ℝ) (t : ℝ) : t ∈ interior (integrableExpSet id (μ.restrict A)) := by
  have h : integrableExpSet id (μ.restrict A) = univ := by
    ext s
    exact iff_true_intro ((hμ s).1.restrict)
  rw [h, interior_univ]
  exact mem_univ _

theorem jumpLaw_tiltedTailMass_eq (κ μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsJumpLaw κ μ) (b t : ℝ) :
    tiltedTailMass μ b t = (μ.tilted (fun z => t * id z)).real (Iic b) := by
  rw [measureReal_def, tilted_mul_apply_eq_ofReal_integral_mgf (X := id),
    ENNReal.toReal_ofReal]
  · rw [integral_div]
    rfl
  · apply integral_nonneg
    intro x
    exact div_nonneg (Real.exp_nonneg _) (mgf_pos (hμ t).1).le

/-- Differentiating the tilted tail probability gives the centered first
moment on that tail, normalized by the moment-generating function. -/
theorem jumpLaw_tiltedTailMass_deriv (κ μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsJumpLaw κ μ) (b t : ℝ) :
    HasDerivAt (tiltedTailMass μ b)
      (((∫ z in Iic b, z * Real.exp (t * z) ∂μ) -
        tiltedTailMass μ b t * (∫ z, z * Real.exp (t * z) ∂μ)) / mgf id μ t) t := by
  have ht₀ : t ∈ interior (integrableExpSet id μ) := by
    simpa only [Measure.restrict_univ] using jumpLaw_exp_interior hμ univ t
  have htB := jumpLaw_exp_interior hμ (Iic b) t
  have hm : mgf id μ t ≠ 0 := (mgf_pos (hμ t).1).ne'
  convert (hasDerivAt_mgf htB).div (hasDerivAt_mgf ht₀) hm using 1
  · rfl
  · unfold tiltedTailMass
    simp only [id_eq]
    field_simp [hm]
    simp only [mul_comm t]
    ring1

/-- In terms of the tilted law itself, the derivative is the difference
between the first moment on the tail and its mass times the total mean. -/
theorem jumpLaw_tiltedTailMass_centered_deriv (κ μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsJumpLaw κ μ) (b t : ℝ) :
    HasDerivAt (tiltedTailMass μ b)
      ((∫ z in Iic b, z ∂μ.tilted (fun z => t * id z)) -
        tiltedTailMass μ b t * ∫ z, z ∂μ.tilted (fun z => t * id z)) t := by
  convert jumpLaw_tiltedTailMass_deriv κ μ hμ b t using 1
  rw [setIntegral_tilted_mul_eq_mgf _ (X := id), integral_tilted_mul_eq_mgf _ (X := id)]
  simp only [id_eq, smul_eq_mul]
  have h (x : ℝ) : Real.exp (t * x) / mgf id μ t * x =
      (x * Real.exp (t * x)) / mgf id μ t := by ring
  simp only [h, integral_div]
  ring

end Diffuse
