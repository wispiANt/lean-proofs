module

public import Chord.MeanMixture

@[expose] public section

open MeasureTheory

namespace Chord

theorem integral_centered_contact (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {m p L : ℝ} {φ : ℝ → ℝ}
    (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : ℝ) 1)
    (hm : (∫ z, z ∂μ) = m) (hφ : ∀ᵐ z ∂μ, φ z = p - L * (z - m)) :
    (∫ z, (m - z) * φ z ∂μ) = L * ∫ z, (z - m)^2 ∂μ := by
  have hi : Integrable (fun z : ℝ => z) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hμ.mono fun _ h => h.1) (hμ.mono fun _ h => h.2)
  have hI : Integrable (fun z : ℝ => m - z) μ := (integrable_const m).sub hi
  have hs : Integrable (fun z : ℝ => (z-m)^2) μ := by
    have hb : ∀ᵐ z ∂μ, (z-m)^2 ≤ (1+|m|)^2 := by
      filter_upwards [hμ] with z hz
      have hle : |z-m| ≤ 1 + |m| := (abs_sub z m).trans
        (by rw [abs_of_nonneg hz.1]; exact add_le_add hz.2 le_rfl)
      rw [← sq_abs (z-m)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle _
    apply (integrable_const ((1+|m|)^2 : ℝ)).mono_nonneg (by fun_prop)
    · exact ae_of_all _ fun _ => sq_nonneg _
    · exact hb
  have he : (fun z => (m-z)*φ z) =ᵐ[μ] fun z => p*(m-z) + L*(z-m)^2 := by
    filter_upwards [hφ] with z hz
    rw [hz]
    ring
  have hmean : (∫ z, m-z ∂μ) = 0 := by
    rw [integral_sub (integrable_const m) hi, integral_const, probReal_univ, smul_eq_mul, one_mul, hm,
      sub_self]
  rw [integral_congr_ae he, integral_add (hI.const_mul p) (hs.const_mul L),
    integral_const_mul, integral_const_mul, hmean, mul_zero, zero_add]

end Chord
