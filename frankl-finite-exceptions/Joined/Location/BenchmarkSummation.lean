module

public import Joined.LastTools.Normal
public import Joined.Location.BenchmarkGaussian
public import Joined.Location.BenchmarkLogAtom
public import Joined.Location.BenchmarkMidpoint

@[expose] public section

namespace Location

open Finset MeasureTheory
open scoped Interval

/-- The Gaussian density and its first skew correction, before division by
the normalizing factor √(2π). -/
noncomputable def benchmarkIntegrand (κ y : ℝ) : ℝ :=
  (1 + κ * (y^3 - 3*y)) * Real.exp (-y^2/2)

/-- Its primitive with zero limit at minus infinity. -/
noncomputable def benchmarkPrimitive (κ y : ℝ) : ℝ :=
  Real.sqrt (2*Real.pi) * LastTools.Phi y +
    κ * ((1-y^2) * Real.exp (-y^2/2))

private theorem benchmark_integral_Iic (κ y : ℝ) :
    (∫ t in Set.Iic y, benchmarkIntegrand κ t) = benchmarkPrimitive κ y := by
  let C := Real.sqrt (2*Real.pi)
  have hC : 0 < C := by dsimp [C]; positivity
  let G (t : ℝ) := Real.exp (-t^2/2)
  let S (t : ℝ) := (t^3 - 3*t) * G t
  have hG : Integrable G := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)
    convert h using 1
    funext t
    simp only [G]
    congr 1
    ring
  have hS : Integrable S := by
    have h3 := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)
      (show (-1 : ℝ) < (3 : ℕ) by norm_num)
    have h1 := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)
      (show (-1 : ℝ) < (1 : ℕ) by norm_num)
    refine (h3.sub (h1.const_mul 3)).congr (Filter.Eventually.of_forall fun t => ?_)
    change t ^ ((3 : ℕ) : ℝ) * Real.exp (-(1/2) * t^2) -
      3 * (t ^ ((1 : ℕ) : ℝ) * Real.exp (-(1/2) * t^2)) =
      (t^3 - 3*t) * Real.exp (-t^2/2)
    rw [Real.rpow_natCast, Real.rpow_natCast, pow_one,
      show -(1 / 2 : ℝ) * t^2 = -t^2 / 2 by ring]
    ring
  have heq : benchmarkIntegrand κ = fun t => G t + κ * S t := by
    funext t; unfold benchmarkIntegrand G S; ring
  have hG' : (∫ t in Set.Iic y, G t) = C * LastTools.Phi y := by
    have heq' : G = fun t => C * LastTools.phi t := by
      funext t
      change Real.exp (-t^2/2) = C * (Real.exp (-t^2/2) / C)
      rw [mul_div_cancel₀ _ hC.ne']
    rw [heq', integral_const_mul]
    rfl
  rw [heq, integral_add hG.integrableOn (hS.const_mul κ).integrableOn,
    integral_const_mul, hG', benchmarkPrimitive]
  change _ + κ * (∫ t in Set.Iic y, (t^3 - 3*t) * Real.exp (-t^2/2)) = _
  rw [benchmark_gaussian_skew_integral]

/-- The exact integral over a finite interval used in the midpoint sum. -/
theorem benchmark_integral_interval (κ a b : ℝ) :
    (∫ t in a..b, benchmarkIntegrand κ t) =
      benchmarkPrimitive κ b - benchmarkPrimitive κ a := by
  have hInt : Integrable (benchmarkIntegrand κ) := by
    have hh (j : ℕ) : Integrable (fun t : ℝ => t^j * Real.exp (-t^2/2)) := by
      have hj := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)
        (show (-1 : ℝ) < (j : ℝ) by have := Nat.cast_nonneg (α := ℝ) j; linarith)
      refine hj.congr (Filter.Eventually.of_forall fun t => ?_)
      dsimp
      rw [Real.rpow_natCast, show -(1/2 : ℝ) * t^2 = -t^2/2 by ring]
    refine ((hh 0).add (((hh 3).sub ((hh 1).const_mul 3)).const_mul κ)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    dsimp [benchmarkIntegrand]
    ring
  rw [← intervalIntegral.integral_Iic_sub_Iic hInt.integrableOn hInt.integrableOn,
    benchmark_integral_Iic, benchmark_integral_Iic]

/-- Sum only the central ranks for the lower benchmark. The two explicit
error terms are the local atom error and the midpoint quadrature error. -/
theorem benchmark_sum_lower (w : ℕ → ℝ) (a h κ M E : ℝ) (N : ℕ)
    (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Set.Icc a (a + (N : ℝ) * h),
      |iteratedDeriv 2 (benchmarkIntegrand κ) t| ≤ M)
    (hAtom : ∀ i < N, h * benchmarkIntegrand κ (a + ((i : ℝ) + 1/2) * h) - E ≤ w i) :
    benchmarkPrimitive κ (a + (N : ℝ) * h) - benchmarkPrimitive κ a -
      (N : ℝ) * (E + M * h^3 / 8) ≤ ∑ i ∈ range N, w i := by
  have hf : ContDiff ℝ 2 (benchmarkIntegrand κ) := by unfold benchmarkIntegrand; fun_prop
  have hmid := benchmark_midpoint_band_of_second_deriv (benchmarkIntegrand κ) hf a h M N hh hM hderiv
  rw [benchmark_integral_interval] at hmid
  have hsum : (∑ i ∈ range N, h * benchmarkIntegrand κ (a + ((i : ℝ) + 1/2) * h)) -
      (N : ℝ) * E ≤ ∑ i ∈ range N, w i := by
    simpa only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum fun i hi => hAtom i (mem_range.mp hi))
  linarith only [(abs_le.mp hmid).2, hsum]

end Location
