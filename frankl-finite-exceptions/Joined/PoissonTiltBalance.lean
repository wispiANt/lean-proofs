module

public import Joined.PoissonStepFive
public import Joined.PoissonTiltLimits

@[expose] public section

/-! Integrating the tilted derivative comparison as in (5.4). -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

namespace Diffuse

/-- The masses of the two tilted tails follow by integrating their
derivatives over the positive and negative half-lines. -/
theorem jumpLaw_tiltedTailMass_balance (κ μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsJumpLaw κ μ) (b : ℝ) (hb : 0 < μ.real (Iic b)) (hc : 0 < μ (Ioi b))
    (D : ℝ → ℝ) (hD : ∀ t, HasDerivAt (tiltedTailMass μ b) (-D t) t)
    (hsgn : ∀ t, 0 ≤ D t) :
    IntegrableOn D (Ioi 0) ∧ IntegrableOn (fun y => D (-y)) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), D y) = μ.real (Iic b) ∧
      (∫ y in Ioi (0 : ℝ), D (-y)) = 1 - μ.real (Iic b) := by
  have p₀ : tiltedTailMass μ b 0 = μ.real (Iic b) := by
    simp [tiltedTailMass, mgf, measureReal_def, Measure.restrict_apply]
  have hposDeriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => -tiltedTailMass μ b t) (D t) t := by
    intro t _
    convert (hD t).neg using 1
    ring
  have hnegDeriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => tiltedTailMass μ b (-t)) (D (-t)) t := by
    intro t _
    convert (hD (-t)).comp t (hasDerivAt_neg t) using 1
    · rfl
    · ring
  have htop := (jumpLaw_tiltedTailMass_atTop κ μ hμ b hc).neg
  have hbot := (jumpLaw_tiltedTailMass_atBot κ μ hμ b hb).comp tendsto_neg_atTop_atBot
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hposDeriv (fun t _ => hsgn t) htop,
    integrableOn_Ioi_deriv_of_nonneg' hnegDeriv (fun t _ => hsgn (-t)) hbot, ?_, ?_⟩
  · simpa only [p₀, neg_zero, sub_neg_eq_add, zero_add] using
      integral_Ioi_of_hasDerivAt_of_nonneg' hposDeriv (fun t _ => hsgn t) htop
  · simpa only [neg_zero, p₀] using
      integral_Ioi_of_hasDerivAt_of_nonneg' hnegDeriv (fun t _ => hsgn (-t)) hbot

/-- Pointwise upper and lower bounds for the tilted derivative imply
the two weighted integral comparisons. -/
theorem jumpLaw_tiltedTailMass_weighted_compare (κ μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsJumpLaw κ μ) (b : ℝ) (hb : 0 < μ.real (Iic b)) (hc : 0 < μ (Ioi b))
    (D U W : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hD : ∀ t, HasDerivAt (tiltedTailMass μ b) (-D t) t) (hsgn : ∀ t, 0 ≤ D t)
    (hU : IntegrableOn U (Ioi 0)) (hW : IntegrableOn W (Ioi 0))
    (hpos : ∀ y > 0, D y ≤ L*U y) (hneg : ∀ y > 0, L*W y ≤ D (-y)) :
    μ.real (Iic b)/L ≤ ∫ y in Ioi (0 : ℝ), U y ∧
      (∫ y in Ioi (0 : ℝ), W y) ≤ (1-μ.real (Iic b))/L := by
  obtain ⟨hi,hj,h₁,h₂⟩ := jumpLaw_tiltedTailMass_balance κ μ hμ b hb hc D hD hsgn
  have hu := setIntegral_mono_on hi (hU.const_mul L) measurableSet_Ioi hpos
  have hw := setIntegral_mono_on (hW.const_mul L) hj measurableSet_Ioi hneg
  rw [h₁, integral_const_mul] at hu
  rw [h₂, integral_const_mul] at hw
  exact ⟨(div_le_iff₀ hL).mpr (by linarith), (le_div_iff₀ hL).mpr (by linarith)⟩

end Diffuse
