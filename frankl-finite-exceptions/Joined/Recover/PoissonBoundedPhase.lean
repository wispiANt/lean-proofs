module

public import Joined.PoissonClosedTail
public import Joined.Recover.PricePoissonInputs

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Diffuse Set
open scoped ENNReal Topology

namespace Window.Recover

/-- The limiting argument in the bounded-variance branch of §7. The moving
cut is closed, so the limsup goes in the direction required for equality. -/
theorem bounded_width_poisson_phase (hMax : PoissonMaximum)
    {lam₀ : ℝ} (hlam : 0 < lam₀)
    {κ₀ : FiniteMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    (hκ₀ : (κ₀ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0) (hμ₀ : IsJumpLaw κ₀ μ₀)
    (μ : ℕ → ProbabilityMeasure ℝ) (threshold : ℕ → ℝ)
    (hT : Tendsto μ atTop (𝓝 μ₀)) (hThresh : Tendsto threshold atTop (𝓝 (-lam₀)))
    (hLow : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      max (Real.exp (-lam₀)) (1/2)-ε ≤ (μ i : Measure ℝ).real (Iic (threshold i))) :
    lam₀ ≤ Real.log 2 ∧ (κ₀ : Measure ℝ) = ENNReal.ofReal lam₀ • Measure.dirac 1 := by
  let b := max (Real.exp (-lam₀)) (1/2)
  have hLimsup := poisson_moving_tail_limsup μ μ₀ threshold (-lam₀) hT hThresh
  have hLow₀ : b ≤ (μ₀ : Measure ℝ).real (Iic (-lam₀)) := by
    by_contra! h
    let ε := (b-(μ₀ : Measure ℝ).real (Iic (-lam₀)))/2
    have hε : 0 < ε := by dsimp [ε]; linarith only [h]
    have hEvt : ∀ᶠ i in atTop, ENNReal.ofReal (b-ε) ≤ (μ i : Measure ℝ) (Iic (threshold i)) := by
      filter_upwards [hLow ε hε] with i hi
      exact (ENNReal.ofReal_le_ofReal hi).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
    have hMass := (le_limsup_of_frequently_le hEvt.frequently).trans hLimsup
    have hPos : 0 ≤ b-ε := by
      have hu : 0 ≤ (μ₀ : Measure ℝ).real (Iic (-lam₀)) := measureReal_nonneg
      dsimp [ε]
      linarith only [h,hu]
    have h' := ENNReal.toReal_mono (measure_ne_top _ _) hMass
    rw [ENNReal.toReal_ofReal hPos] at h'
    change b-ε ≤ (μ₀ : Measure ℝ).real (Iic (-lam₀)) at h'
    dsimp [ε] at h'
    linarith only [h,h']
  have hBound := hMax (κ₀ : Measure ℝ) (μ₀ : Measure ℝ) hκ₀ hμ₀ lam₀ hlam
  exact hBound.2 (le_antisymm hBound.1 hLow₀)

end Window.Recover
