module

public import Joined.PoissonStationarity

@[expose] public section

/-! Splitting a centered jump law into its finite shell and the complement. -/

open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

theorem poisson_shell_decomposition (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ≥0) (Q R : ProbabilityMeasure ℝ),
      (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 ∧
      (poissonLevyMeasure κ).restrict (poissonMarkShell ε) = (r:ℝ≥0∞) • (Q : Measure ℝ) ∧
      IsJumpLaw (κ.restrict (poissonMarkShell ε)ᶜ) R ∧
      P = poissonLawTranslate (poissonLawSum R (poissonCompound r Q)) (-poissonAddedMean r Q) := by
  let S := poissonMarkShell ε
  let ν := (poissonLevyMeasure κ).restrict S
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have h₀ : 0 ∉ S := by
    change ¬ ε ≤ |(0:ℝ)|
    simpa only [abs_zero] using hε.not_ge
  letI : IsFiniteMeasure ν := poisson_levy_shell_finite κ hε
  have hν : ν (Icc (-1:ℝ) 1)ᶜ = 0 := le_antisymm
    ((Measure.restrict_le_self (μ := poissonLevyMeasure κ) (s := S) _).trans_eq
      (withDensity_absolutelyContinuous _ _ hκ)) bot_le
  obtain ⟨r,Q,he,hQ⟩ := poisson_direction_normalize ⟨ν,inferInstance⟩ hν
  change ν = (r:ℝ≥0∞) • (Q : Measure ℝ) at he
  have hW : poissonAddedComponent r Q = κ.restrict S := by
    rw [← poisson_direction_weight_added,← he]
    exact poisson_weight_levy_restrict κ S hS h₀
  let η := κ.restrict Sᶜ
  have hη : η (Icc (-1:ℝ) 1)ᶜ = 0 := le_antisymm
    ((Measure.restrict_le_self (μ := κ) (s := Sᶜ) _).trans_eq hκ) bot_le
  obtain ⟨R,hR⟩ := poisson_jump_law_exists η hη
  have hsum : η + poissonAddedComponent r Q = κ := by
    rw [hW,add_comm]
    exact Measure.restrict_add_restrict_compl hS
  have hT := poisson_added_compensated_law η hη R hR r Q hQ
  rw [hsum] at hT
  exact ⟨r,Q,R,hQ,he,hR,poisson_jump_law_unique hP hT⟩

end Diffuse
