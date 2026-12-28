module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal

namespace Curved

set_option maxHeartbeats 800000 in
/-- A linear contrast of the independent normal coordinates in the
conditional filling model is a real Gaussian, with variance the sum of
its squared coefficients. -/
theorem gaussian_contrast_law {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    HasLaw (fun g : ι → ℝ => ∑ i, b i * g i)
      (gaussianReal 0 (Real.toNNReal (∑ i, b i ^ 2)))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  let μ := Measure.pi fun _ : ι => gaussianReal 0 1
  let X := fun g : ι → ℝ => ∑ i, b i * g i
  have meas : Measurable X := by dsimp [X]; fun_prop
  refine ⟨meas.aemeasurable, ?_⟩
  change μ.map X = gaussianReal 0 _
  haveI : IsFiniteMeasure (μ.map X) := by infer_instance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, integral_map meas.aemeasurable (by fun_prop), charFun_gaussianReal]
  calc
    _ = ∫ g : ι → ℝ, ∏ i, Complex.exp ((g i : ℂ) * (↑(b i * t) : ℂ) * I) ∂μ := by
      congr 1
      funext g
      dsimp only [X]
      simp only [ofReal_sum, ofReal_mul, mul_sum, sum_mul, Complex.exp_sum]
      exact prod_congr rfl fun i _ => by congr 1; ring
    _ = ∏ i, charFun (gaussianReal 0 1) (b i * t) := by
      dsimp [μ]
      rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) =>
        Complex.exp ((x : ℂ) * (↑(b i * t) : ℂ) * I))]
      congr 1
      funext i
      rw [charFun_apply_real]
      congr 1
      funext x
      congr 1
      ring
    _ = _ := by
      simp only [charFun_gaussianReal, ofReal_zero, zero_mul, NNReal.coe_one,
        ofReal_one, one_mul, zero_sub, Real.coe_toNNReal _ (sum_nonneg fun i _ => sq_nonneg (b i))]
      rw [← Complex.exp_sum]
      congr 1
      simp only [ofReal_mul, ofReal_pow, ofReal_sum, mul_pow, mul_zero, zero_mul, zero_sub]
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]

end Curved
