module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set

namespace Curved

/-- Cutting the distinguished row weight to its cone loses at most the
weight cap times the probability of the excluded event. -/
theorem masked_weight_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {bad : Set Ω} (bad_meas : MeasurableSet bad)
    (W mask : Ω → ℝ) (m_meas : Measurable mask) (intW : Integrable W μ)
    {C G : ℝ}
    (cap : ∀ x, 0 ≤ W x ∧ W x ≤ C) (mask01 : ∀ x, 0 ≤ mask x ∧ mask x ≤ 1)
    (on : ∀ x ∉ bad, mask x = 1) (unmasked : G ≤ ∫ x, W x ∂μ) :
    G - C * μ.real bad ≤ ∫ x, W x * mask x ∂μ := by
  let kept := fun x => W x * mask x
  have hk : Integrable kept μ := by
    have meas : AEStronglyMeasurable kept μ := intW.aestronglyMeasurable.mul m_meas.aestronglyMeasurable
    refine intW.mono' meas (Filter.Eventually.of_forall fun x => ?_)
    change ‖W x * mask x‖ ≤ W x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cap x).1 (mask01 x).1)]
    exact mul_le_of_le_one_right (cap x).1 (mask01 x).2
  let lost := fun x => W x - kept x
  have hl : Integrable lost μ := intW.sub hk
  have hb : Integrable (bad.indicator fun _ => C) μ := (integrable_const C).indicator bad_meas
  have hle : ∀ x, lost x ≤ bad.indicator (fun _ => C) x := by
    intro x
    by_cases hx : x ∈ bad
    · rw [indicator_of_mem hx]
      change W x - W x * mask x ≤ C
      exact (sub_le_self _ (mul_nonneg (cap x).1 (mask01 x).1)).trans (cap x).2
    · rw [indicator_of_notMem hx]
      change W x - W x * mask x ≤ 0
      rw [on x hx, mul_one, sub_self]
  have m := integral_mono hl hb hle
  rw [integral_indicator_const C bad_meas, smul_eq_mul, mul_comm] at m
  have kept_eq : (∫ x, lost x ∂μ) = (∫ x, W x ∂μ) - ∫ x, kept x ∂μ :=
    integral_sub intW hk
  rw [kept_eq] at m
  change _ ≤ ∫ x, kept x ∂μ
  linarith only [m, unmasked]

end Curved
