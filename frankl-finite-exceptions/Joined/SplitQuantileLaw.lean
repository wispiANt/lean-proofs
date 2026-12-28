module

public import Mathlib.MeasureTheory.Measure.Interval
public import Joined.TestTransfer

@[expose] public section

/-! The probability-integral transform and the split count quantile law.

The quantile argument follows earlier work on this problem, with the split
law represented by an arbitrary probability measure on the natural numbers. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

namespace Diffuse

abbrev splitStandardGaussian : Measure ℝ := gaussianReal 0 1

private theorem gaussian_cdf_strictMono : StrictMono (cdf splitStandardGaussian) := by
  intro x y hxy
  have hpositive : splitStandardGaussian (Ioc x y) ≠ 0 := by
    intro hz
    have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero hz
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hv
    exact (not_le_of_gt hxy) (sub_nonpos.mp hv)
  rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr hxy.le)
    measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _)] at hpositive
  have hlt : splitStandardGaussian (Iic x) < splitStandardGaussian (Iic y) :=
    lt_of_le_of_ne (measure_mono (Iic_subset_Iic.mpr hxy.le))
      (fun h => hpositive (by rw [h, tsub_self]))
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
  exact ENNReal.toReal_strict_mono (measure_ne_top _ _) hlt

private theorem gaussian_cdf_pos (x : ℝ) : 0 < cdf splitStandardGaussian x :=
  (cdf_nonneg splitStandardGaussian (x - 1)).trans_lt (gaussian_cdf_strictMono (by linarith))

private theorem gaussian_cdf_lt_one (x : ℝ) : cdf splitStandardGaussian x < 1 :=
  (gaussian_cdf_strictMono (show x < x + 1 by linarith)).trans_le (cdf_le_one splitStandardGaussian (x + 1))

/-- A standard Gaussian evaluated at its own CDF has uniform mass below
every cutoff in the closed unit interval. -/
theorem gaussian_cdf_mass (u : ℝ) (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    splitStandardGaussian {z | cdf splitStandardGaussian z ≤ u} = ENNReal.ofReal u := by
  rcases h₀.eq_or_lt with rfl | hu₀
  · have he : {z | cdf splitStandardGaussian z ≤ 0} = ∅ := by
      ext z
      simp [(gaussian_cdf_pos z).not_ge]
    simp [he]
  rcases h₁.eq_or_lt with rfl | hu₁
  · have he : {z | cdf splitStandardGaussian z ≤ 1} = univ := by
      ext z
      simp [cdf_le_one splitStandardGaussian]
    simp [he]
  have : NullSingletonClass splitStandardGaussian := nullSingletonClass_gaussianReal one_ne_zero
  have hc : Continuous (cdf splitStandardGaussian) := continuous_iff_continuousAt.mpr
    (cdf_continuousAt_of_null_singletons splitStandardGaussian)
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (μ := splitStandardGaussian)).eventually (gt_mem_nhds hu₀)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (μ := splitStandardGaussian)).eventually (lt_mem_nhds hu₁)).exists
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩
  have he : {z | cdf splitStandardGaussian z ≤ u} = Iic x := by
    ext z
    exact hx ▸ gaussian_cdf_strictMono.le_iff_le
  rw [he, ← ofReal_measureReal, ← cdf_eq_real, hx]

def gaussianNatQuantile (μ : Measure ℕ) (z : ℝ) : ℕ :=
  sInf {n : ℕ | cdf (gaussianReal 0 1) z ≤ μ.real (Iic n)}

private theorem natCDF_tendsto_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ => μ.real (Iic n)) atTop (𝓝 1) := by
  have hu : ⋃ n : ℕ, Iic n = univ := by
    ext x
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact ⟨x, le_rfl⟩
  have hm := tendsto_measure_iUnion_atTop (μ := μ) monotone_Iic
  rw [hu, measure_univ] at hm
  simpa [measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hm

theorem gaussianNatQuantile_le (μ : Measure ℕ) [IsProbabilityMeasure μ] (z : ℝ) (n : ℕ) :
    gaussianNatQuantile μ z ≤ n ↔ cdf splitStandardGaussian z ≤ μ.real (Iic n) := by
  have hne : {n : ℕ | cdf splitStandardGaussian z ≤ μ.real (Iic n)}.Nonempty := by
    obtain ⟨m, hm⟩ := ((natCDF_tendsto_one μ).eventually (lt_mem_nhds (gaussian_cdf_lt_one z))).exists
    exact ⟨m, hm.le⟩
  refine ⟨fun h => ?_, fun h => Nat.sInf_le h⟩
  exact (Nat.sInf_mem hne).trans (measureReal_mono (Iic_subset_Iic.mpr h))

/-- Each split count may be generated as a measurable quantile of an
independent standard Gaussian draw. -/
theorem gaussianNatQuantile_measurePreserving (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    MeasurePreserving (gaussianNatQuantile μ) (gaussianReal 0 1) μ := by
  have hpre (n : ℕ) :
      gaussianNatQuantile μ ⁻¹' Iic n = {z | cdf splitStandardGaussian z ≤ μ.real (Iic n)} := by
    ext z
    exact gaussianNatQuantile_le μ z n
  have hm : Measurable (gaussianNatQuantile μ) := by
    apply measurable_of_Iic
    intro n
    rw [hpre]
    exact measurableSet_le (cdf splitStandardGaussian).mono.measurable measurable_const
  refine ⟨hm, ?_⟩
  apply Measure.ext_of_Iic
  intro n
  rw [Measure.map_apply hm measurableSet_Iic, hpre,
    gaussian_cdf_mass _ measureReal_nonneg ((measureReal_mono (subset_univ _)).trans (by simp)),
    ofReal_measureReal]

end Diffuse
