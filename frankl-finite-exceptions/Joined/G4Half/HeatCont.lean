module

public import Joined.PriceNoiseHeat

@[expose] public section

/-! Bounds and joint continuity of Gaussian averages. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {m M : ℝ}

lemma integrable_shift (hf : Measurable f) (hm : ∀ y, m ≤ f y) (hM : ∀ y, f y ≤ M)
    (s : ℝ) (x : E) : Integrable (fun z ↦ f (x + √s • z)) (stdGaussian E) := by
  refine Integrable.of_bound (C := max |m| |M|) ?_ (Eventually.of_forall fun z ↦ ?_)
  · exact (hf.comp (by fun_prop)).aestronglyMeasurable
  · exact abs_le_max_abs_abs (hm _) (hM _)

lemma le_heat (hf : Measurable f) (hm : ∀ y, m ≤ f y) (hM : ∀ y, f y ≤ M) (s : ℝ) (x : E) :
    m ≤ heat f s x := by
  have := integral_mono (integrable_const m) (integrable_shift hf hm hM s x) (fun z ↦ hm _)
  simpa [heat] using this

lemma heat_le (hf : Measurable f) (hm : ∀ y, m ≤ f y) (hM : ∀ y, f y ≤ M) (s : ℝ) (x : E) :
    heat f s x ≤ M := by
  have := integral_mono (integrable_shift hf hm hM s x) (integrable_const M) (fun z ↦ hM _)
  simpa [heat] using this

@[simp] lemma heat_zero (x : E) : heat f 0 x = f x := by simp [heat]

/-- Joint continuity for continuous data, up to time zero. -/
lemma continuous_heat (hf : Continuous f) (hm : ∀ y, m ≤ f y) (hM : ∀ y, f y ≤ M) :
    Continuous (fun p : ℝ × E ↦ heat f p.1 p.2) := by
  unfold heat
  refine continuous_of_dominated (bound := fun _ ↦ max |m| |M|) (fun p ↦ ?_) (fun p ↦ ?_)
    (integrable_const _) (Eventually.of_forall fun z ↦ by fun_prop)
  · exact (integrable_shift hf.measurable hm hM p.1 p.2).aestronglyMeasurable
  · exact Eventually.of_forall fun z ↦ abs_le_max_abs_abs (hm _) (hM _)

/-- Joint continuity for measurable data at positive times. -/
lemma continuousAt_heat (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (hM : ∀ y, f y ≤ M)
    {s : ℝ} (hs : 0 < s) (x : E) :
    ContinuousAt (fun p : ℝ × E ↦ heat f p.1 p.2) (s, x) := by
  have ev : ∀ᶠ p : ℝ × E in 𝓝 (s, x), s / 2 < p.1 ∧ p.1 < 2 * s ∧ ‖p.2 - x‖ < 1 := by
    have h1 : ContinuousAt (fun p : ℝ × E ↦ p.1) (s, x) := continuousAt_fst
    have h2 : ContinuousAt (fun p : ℝ × E ↦ ‖p.2 - x‖) (s, x) := by fun_prop
    exact (h1.eventually (lt_mem_nhds (by simp; linarith))).and
      ((h1.eventually (gt_mem_nhds (by simp; linarith))).and
        (h2.eventually (gt_mem_nhds (by simp))))
  have hM0 : 0 ≤ M := (h0 x).trans (hM x)
  have e : (fun p : ℝ × E ↦ heat f p.1 p.2) =ᶠ[𝓝 (s, x)]
      fun p ↦ (2 * π * p.1) ^ (-(finrank ℝ E : ℝ) / 2) *
        ∫ y, f y * rexp (-(1 / (2 * p.1)) * ‖y - p.2‖ ^ 2) := by
    filter_upwards [ev] with p hp
    exact integral_shift_scale f p.2 (by linarith [hp.1])
  refine ContinuousAt.congr ?_ e.symm
  refine ContinuousAt.mul ?_ ?_
  · refine ContinuousAt.rpow_const (by fun_prop) (Or.inl ?_)
    simp only; positivity
  · refine continuousAt_of_dominated
      (bound := fun y ↦ M * (rexp (1 / (4 * s)) * rexp (-(1 / (8 * s)) * ‖y - x‖ ^ 2))) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun p ↦ (hf.mul ?_).aestronglyMeasurable
      exact Continuous.measurable (by fun_prop)
    · filter_upwards [ev] with p hp
      refine Eventually.of_forall fun y ↦ ?_
      have hp1 : 0 < p.1 := by linarith [hp.1]
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (h0 y), abs_of_pos (exp_pos _)]
      refine mul_le_mul (hM y) ?_ (exp_pos _).le hM0
      rw [← exp_add, exp_le_exp]
      have h3 : ‖y - x‖ ^ 2 ≤ 2 * ‖y - p.2‖ ^ 2 + 2 := by
        have : ‖y - x‖ ≤ ‖y - p.2‖ + ‖p.2 - x‖ := by
          simpa using norm_add_le (y - p.2) (p.2 - x)
        nlinarith [norm_nonneg (y - x), norm_nonneg (y - p.2), norm_nonneg (p.2 - x),
          sq_nonneg (‖y - p.2‖ - ‖p.2 - x‖), hp.2.2]
      have h4 : 1 / (4 * s) ≤ 1 / (2 * p.1) := by
        apply one_div_le_one_div_of_le <;> linarith [hp.2.1]
      have h5 : 1 / (4 * s) * ‖y - p.2‖ ^ 2 ≤ 1 / (2 * p.1) * ‖y - p.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      have h6 : 1 / (8 * s) * ‖y - x‖ ^ 2 ≤ 1 / (8 * s) * (2 * ‖y - p.2‖ ^ 2 + 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h7 : 1 / (8 * s) * (2 * ‖y - p.2‖ ^ 2 + 2) =
          1 / (4 * s) * ‖y - p.2‖ ^ 2 + 1 / (4 * s) := by field_simp; ring
      linarith
    · have := integrable_exp_shift (E := E) (b := 1 / (8 * s)) (by positivity) x 0
      simp only [inner_zero_left, add_zero] at this
      exact (this.const_mul _).const_mul _
    · refine Eventually.of_forall fun y ↦ ?_
      have : (2 * s) ≠ 0 := by positivity
      fun_prop (disch := simpa using this)

end HalfBound
