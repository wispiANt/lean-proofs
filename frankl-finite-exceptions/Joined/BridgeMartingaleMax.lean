module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Martingale.OptionalStopping

@[expose] public section

/-! Maximal estimates for the Gaussian partial sums inside terminal
bridge intervals. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Diffuse

/-- Independent normalized factors form the exponential martingale
when multiplied over prefixes. -/
theorem bridge_independent_product_martingale {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ i, StronglyMeasurable (X i))
    (hind : iIndepFun X μ) (hmean : ∀ i, ∫ w, X i w ∂μ = 1)
    (hint : ∀ n, Integrable (fun w => ∏ i ∈ range (n+1), X i w) μ) :
    Martingale (fun n w => ∏ i ∈ range (n+1), X i w) (Filtration.natural X hmeas) μ := by
  let F := Filtration.natural X hmeas
  let P (n : ℕ) (w : Ω) := ∏ i ∈ range (n+1), X i w
  have hA : StronglyAdapted F P := by
    intro n
    refine Finset.stronglyMeasurable_fun_prod _ fun i hi => ?_
    exact (Filtration.stronglyAdapted_natural hmeas i).mono (F.mono (Nat.le_of_lt_succ (mem_range.mp hi)))
  refine martingale_nat hA hint (fun n => ?_)
  have hP : P (n+1) = P n * X (n+1) := by
    funext w
    exact prod_range_succ _ _
  change P n =ᵐ[μ] μ[P (n+1) | F n]
  rw [hP]
  have h := condExp_mul_of_stronglyMeasurable_left (m := F n) (hA n)
    (show Integrable (P n * X (n+1)) μ by rw [← hP]; exact hint _)
    (integrable_of_integral_eq_one (hmean _))
  have hi := hind.condExp_natural_ae_eq_of_lt hmeas n.lt_succ_self
  filter_upwards [h,hi] with w hw hw'
  rw [hw,Pi.mul_apply,hw',hmean,mul_one]

/-- A nonnegative martingale with terminal expectation one crosses a
positive level with probability at most the reciprocal level. -/
theorem bridge_martingale_crossing {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (P : ℕ → Ω → ℝ) (hM : Martingale P F μ)
    (hP : 0 ≤ P) (n : ℕ) (hmean : ∫ w, P n w ∂μ = 1)
    (b : ℝ≥0) (hb : 0 < b) :
    μ {w | ∃ j ≤ n, (b : ℝ) ≤ P j w} ≤ (b : ℝ≥0∞)⁻¹ := by
  have hset : {w | ∃ j ≤ n, (b : ℝ) ≤ P j w} =
    {w | (b : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k => P k w} := by
    ext w
    simp [Finset.le_sup'_iff]
  rw [hset]
  have h := maximal_ineq hM.submartingale hP (ε := b) n
  have hi := setIntegral_le_integral (s := {w | (b : ℝ) ≤
    (range (n+1)).sup' nonempty_range_add_one fun j => P j w})
    (hM.integrable n) (ae_of_all μ fun w => hP n w)
  rw [hmean] at hi
  have h₁ := h.trans (ENNReal.ofReal_le_ofReal hi)
  rw [ENNReal.ofReal_one] at h₁
  have hb₀ : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have hbTop : (b : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  apply (ENNReal.mul_le_mul_iff_left hb₀ hbTop).mp
  rw [mul_comm ((b : ℝ≥0∞)⁻¹),ENNReal.mul_inv_cancel hb₀ hbTop,mul_comm]
  exact h₁

end Diffuse
