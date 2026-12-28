module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Joined.PoissonComplexLimit
public import Joined.PoissonFiniteIntensity

@[expose] public section

/-! Bounded-intensity approximations of a finite squared-jump measure. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

noncomputable section

namespace Diffuse

def poissonCutDensity (n : ℕ) (w : ℝ) : ℝ :=
  min ((n:ℝ)+1) (w^2)⁻¹

def poissonCutIntensity (κ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  κ.withDensity (fun w => ENNReal.ofReal (poissonCutDensity n w))

def poissonCutGaussian (κ : Measure ℝ) : ℝ≥0 := (κ {0}).toNNReal

def poissonCutMeasure (κ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  poissonFiniteIntensityMeasure (poissonCutIntensity κ n) (poissonCutGaussian κ)

private theorem poissonCutDensity_measurable (n : ℕ) : Measurable (poissonCutDensity n) := by
  unfold poissonCutDensity
  fun_prop

private theorem poissonCutDensity_nonneg (n : ℕ) (w : ℝ) : 0 ≤ poissonCutDensity n w := by
  unfold poissonCutDensity
  positivity

instance poissonCutIntensity_finite (κ : Measure ℝ) [IsFiniteMeasure κ] (n : ℕ) :
    IsFiniteMeasure (poissonCutIntensity κ n) := by
  refine ⟨?_⟩
  rw [poissonCutIntensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((n:ℝ)+1))
     (fun w => ENNReal.ofReal_le_ofReal (min_le_left _ _))).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem poissonCut_weight (n : ℕ) (w : ℝ) :
    poissonCutDensity n w * w^2 = min (((n:ℝ)+1)*w^2) 1 := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [poissonCutDensity,min_mul_of_nonneg _ _ (sq_nonneg _),
      inv_mul_cancel₀ (pow_ne_zero _ hw)]

def poissonCutWeight (n : ℕ) (w : ℝ) : ℝ :=
  min (((n:ℝ)+1)*w^2) 1

private theorem poissonCutWeight_measurable (n : ℕ) : Measurable (poissonCutWeight n) := by
  unfold poissonCutWeight
  fun_prop

private theorem poissonCutWeight_nonneg (n : ℕ) (w : ℝ) : 0 ≤ poissonCutWeight n w := by
  unfold poissonCutWeight
  positivity

private theorem poissonCutWeight_le (n : ℕ) (w : ℝ) : poissonCutWeight n w ≤ 1 :=
  min_le_right _ _

theorem poissonCutMeasure_eq (κ : Measure ℝ) [IsFiniteMeasure κ] (n : ℕ) :
    poissonCutMeasure κ n =
      κ.restrict ({0} : Set ℝ) + κ.withDensity (fun w => ENNReal.ofReal (poissonCutWeight n w)) := by
  unfold poissonCutMeasure poissonFiniteIntensityMeasure poissonCutGaussian poissonCutIntensity
  rw [Measure.restrict_singleton,ENNReal.coe_toNNReal (measure_ne_top κ _)]
  congr 1
  change ((κ.withDensity (fun w => ENNReal.ofReal (poissonCutDensity n w))).withDensity
    (fun w => ((w^2).toNNReal : ℝ≥0∞))) = _
  rw [← withDensity_mul κ (poissonCutDensity_measurable n).ennreal_ofReal
    (show Measurable (fun w : ℝ => ((w^2).toNNReal : ℝ≥0∞)) by fun_prop)]
  congr 1
  funext w
  change ENNReal.ofReal (poissonCutDensity n w) * ((w^2).toNNReal : ℝ≥0∞) =
    ENNReal.ofReal (poissonCutWeight n w)
  have hm := ENNReal.ofReal_mul (p := poissonCutDensity n w) (q := w^2) (poissonCutDensity_nonneg n w)
  change ENNReal.ofReal (poissonCutDensity n w) * ENNReal.ofReal (w^2) = _
  rw [← hm,poissonCut_weight]
  rfl

theorem poissonCutMeasure_le (κ : Measure ℝ) [IsFiniteMeasure κ] (n : ℕ) :
    poissonCutMeasure κ n ≤ κ := by
  rw [poissonCutMeasure_eq]
  have h : κ.withDensity (fun w => ENNReal.ofReal (poissonCutWeight n w)) ≤ κ.restrict ({0} : Set ℝ)ᶜ := by
    rw [← withDensity_indicator_one (measurableSet_singleton _).compl]
    apply withDensity_mono
    refine ae_of_all _ fun w => ?_
    by_cases hw : w = 0
    · simp [hw,poissonCutWeight]
    · simpa [hw] using ENNReal.ofReal_le_ofReal (poissonCutWeight_le n w)
  calc
    _ ≤ κ.restrict ({0} : Set ℝ) + κ.restrict ({0} : Set ℝ)ᶜ := add_le_add_right h _
    _ = κ := Measure.restrict_add_restrict_compl (measurableSet_singleton _)

instance poissonCutMeasure_finite (κ : Measure ℝ) [IsFiniteMeasure κ] (n : ℕ) :
    IsFiniteMeasure (poissonCutMeasure κ n) :=
  ⟨(poissonCutMeasure_le κ n _).trans_lt (measure_lt_top _ _)⟩

theorem poissonCutMeasure_support (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (n : ℕ) :
    poissonCutMeasure κ n (Icc (-1:ℝ) 1)ᶜ = 0 :=
  le_antisymm ((poissonCutMeasure_le κ n _).trans_eq hκ) bot_le

theorem poissonCutMeasure_exists (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (n : ℕ) :
    ∃ P : ProbabilityMeasure ℝ, IsJumpLaw (poissonCutMeasure κ n) P := by
  have hs : poissonCutIntensity κ n (Icc (-1:ℝ) 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ hκ
  exact poisson_finite_intensity_exists (poissonCutIntensity κ n) hs _

private theorem poissonCutWeight_eventually (w : ℝ) (hw : w ≠ 0) :
    ∀ᶠ n : ℕ in atTop, poissonCutWeight n w = 1 := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/(w^2))
  filter_upwards [h] with n hn
  have hpos : 0 < w^2 := sq_pos_of_ne_zero hw
  have hp := (div_le_iff₀ hpos).mp hn
  exact min_eq_right (hp.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpos.le))

set_option maxHeartbeats 900000 in
theorem poissonCutMeasure_exponent_tendsto (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (t : ℝ) :
    Tendsto (fun n => poissonExponent (poissonCutMeasure κ n) t) atTop
      (𝓝 (poissonExponent κ t)) := by
  let u (w : ℝ) := ∫ y in (0:ℝ)..1, (1-y)*Real.exp (t*y*w)
  let A : Set ℝ := {0}
  have hA : MeasurableSet A := measurableSet_singleton _
  have hi : Integrable u κ := poisson_jumpKernel_integrable κ t hκ
  have hp (n : ℕ) : (∫ w, u w ∂poissonCutMeasure κ n) =
      (∫ w, u w ∂κ.restrict A) + ∫ w, poissonCutWeight n w * u w ∂κ := by
    rw [poissonCutMeasure_eq,integral_add_measure hi.restrict (hi.mono_measure ?_)]
    · change (_ + ∫ w, u w ∂κ.withDensity (fun w => ((poissonCutWeight n w).toNNReal : ℝ≥0∞))) = _
      rw [integral_withDensity_eq_integral_smul
        (f := fun w => (poissonCutWeight n w).toNNReal) (poissonCutWeight_measurable n).real_toNNReal]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun w => by
        change ((poissonCutWeight n w).toNNReal : ℝ) * u w = _
        rw [Real.coe_toNNReal _ (poissonCutWeight_nonneg n w)]
    · calc
        _ ≤ κ.withDensity 1 := withDensity_mono
          (ae_of_all _ fun w => ENNReal.ofReal_le_one.mpr (poissonCutWeight_le n w))
        _ = _ := withDensity_one
  have hconv : Tendsto (fun n => ∫ w, poissonCutWeight n w*u w ∂κ) atTop
      (𝓝 (∫ w, Aᶜ.indicator u w ∂κ)) := by
    apply tendsto_integral_of_dominated_convergence (fun w => ‖u w‖)
    · exact fun n => (poissonCutWeight_measurable n).aestronglyMeasurable.mul hi.aestronglyMeasurable
    · exact hi.norm
    · exact fun n => ae_of_all _ fun w => by
        rw [norm_mul,Real.norm_of_nonneg (poissonCutWeight_nonneg n w)]
        exact mul_le_of_le_one_left (norm_nonneg _) (poissonCutWeight_le n w)
    · exact ae_of_all _ fun w => by
        by_cases hw : w = 0
        · simp [hw,poissonCutWeight,A]
        · rw [indicator_of_mem (by simp [A,hw])]
          exact tendsto_const_nhds.congr' ((poissonCutWeight_eventually w hw).mono
            fun n hn => by change u w = poissonCutWeight n w*u w; rw [hn,one_mul])
  change Tendsto (fun n => t^2*(∫ w, u w ∂poissonCutMeasure κ n)) atTop
    (𝓝 (t^2*(∫ w, u w ∂κ)))
  simp_rw [hp]
  rw [integral_indicator hA.compl] at hconv
  have h := hconv.const_add (∫ w, u w ∂κ.restrict A)
  rw [← integral_add_measure hi.restrict hi.restrict, Measure.restrict_add_restrict_compl hA] at h
  exact h.const_mul _

end Diffuse
