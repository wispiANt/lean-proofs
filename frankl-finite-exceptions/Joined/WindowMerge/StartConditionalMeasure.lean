module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WindowMerge

/-- Average a conditional path comparison over arbitrary private
randomness or reference data, using its conditional L² norms. -/
theorem continuous_start_conditional_average {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B D : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (hD : Integrable D μ)
    (hA₀ : 0 ≤ᵐ[μ] A) (hB₀ : 0 ≤ᵐ[μ] B)
    (h : ∀ᵐ x ∂μ, |D x| ≤ C*A x*B x) :
    |∫ x, D x ∂μ| ≤ C*Real.sqrt (∫ x, (A x)^2 ∂μ)*Real.sqrt (∫ x, (B x)^2 ∂μ) := by
  have hAB := hA.mul hB (r := 1)
  have hI : Integrable (fun x => C*(A x*B x)) μ := (memLp_one_iff_integrable.1 hAB).const_mul _
  have hpoint : ∀ᵐ x ∂μ, |D x| ≤ C*(A x*B x) :=
    h.mono fun _ hx => by rwa [← mul_assoc]
  have hbound : |∫ x, D x ∂μ| ≤ C*(∫ x, A x*B x ∂μ) := by
    rw [← integral_const_mul]
    exact (abs_integral_le_integral_abs (f := D) (μ := μ)).trans (integral_mono_ae hD.abs hI hpoint)
  have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 (by norm_num)
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg hc hA₀ hB₀
    (by simpa only [ENNReal.ofReal_ofNat] using hA) (by simpa only [ENNReal.ofReal_ofNat] using hB)
  have he (x : ℝ) : x^(2:ℝ) = x^2 := Real.rpow_two _
  simp only [he,← Real.sqrt_eq_rpow] at hs
  exact hbound.trans ((mul_le_mul_of_nonneg_left hs hC).trans_eq (by ring))

end WindowMerge
