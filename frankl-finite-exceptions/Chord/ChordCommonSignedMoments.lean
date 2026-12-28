module

public import Chord.ChordTauCommonCoordinate
public import Chord.ChordDensityCovariance

@[expose] public section

/-! Express every signed power of the common variance coordinate
as a covariance under the normalized negative-half density. -/

open Set MeasureTheory Filter

namespace Chord.AnalyticKernel

theorem commonVarianceCoordinate_power_integrable {v : ℝ} (hv : 0 < v)
    {w : ℝ → ℝ} (hw : IntegrableOn w (Ioi 0)) (k : ℕ) :
    IntegrableOn (fun t => (t/(1+v*t))^k*w t) (Ioi 0) := by
  apply (hw.norm.const_mul ((1/v)^k)).mono'
  · exact ((measurable_id.div (measurable_const.add (measurable_const.mul measurable_id))).pow_const k
      ).aestronglyMeasurable.mul hw.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
    have ht' := mem_Ioi.mp ht
    have hD : 0 < 1+v*t := by positivity
    have ht₀ : 0 ≤ t/(1+v*t) := div_nonneg ht'.le hD.le
    have ht₁ : t/(1+v*t) ≤ 1/v := by
      apply (div_le_div_iff₀ hD hv).mpr
      linarith only [mul_comm t v]
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg ht₀,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₀ ht₁ k) (abs_nonneg _)

end Chord.AnalyticKernel
