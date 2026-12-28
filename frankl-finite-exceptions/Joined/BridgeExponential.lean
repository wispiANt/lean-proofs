module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

/-! Uniform exponential moments and endpoint failure bounds for §3.2. -/

open Finset MeasureTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

/-- A squared sub-Gaussian innovation with the paper's tail bound
has an exponential moment bounded by the exponential of a linear term. -/
theorem bridge_innovation_exp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (hn : ∀ ω, 0 ≤ X ω) (ht : ∀ t : ℝ, 0 ≤ t →
      μ {ω | t < X ω} ≤ ENNReal.ofReal (2 * Real.exp (-(t/2))))
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1 / 8) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω)) ∂μ) ≤ ENNReal.ofReal (Real.exp (6*s)) := by
  let g (t : ℝ) := s * Real.exp (s*t)
  have hc : Continuous g := by dsimp [g]; fun_prop
  have hg (t : ℝ) : 0 ≤ g t := mul_nonneg hs (Real.exp_nonneg _)
  have hG (t : ℝ) : (∫ u in (0 : ℝ)..t, g u) = Real.exp (s*t)-1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => ((hasDerivAt_id y).const_mul s).exp.congr_deriv (by simp [g,mul_comm]))
      (hc.intervalIntegrable _ _)]
    simp
  have hl := lintegral_comp_eq_lintegral_meas_lt_mul μ (ae_of_all μ hn) hX.aemeasurable
    (fun t _ => hc.intervalIntegrable 0 t) (ae_of_all _ hg)
  simp_rw [hG] at hl
  let a := s-1/2
  have ha : a < 0 := by dsimp [a]; linarith
  let w (t : ℝ) := 2*s*Real.exp (a*t)
  have hw (t : ℝ) : 0 ≤ w t := by dsimp [w]; positivity
  have hi : IntegrableOn w (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul _
  have hbound : (∫⁻ t in Set.Ioi 0, μ {ω | t < X ω} * ENNReal.ofReal (g t)) ≤
      ENNReal.ofReal (2*s/(1/2-s)) := by
    calc
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (w t) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
        have h := mul_le_mul_left (ht t (le_of_lt ht')) (ENNReal.ofReal (g t))
        refine h.trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [w,g,a]
        rw [show (s-1/2)*t = -(t/2)+s*t by ring, Real.exp_add]
        ring
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hw)]
        dsimp only [w]
        rw [integral_const_mul, integral_exp_mul_Ioi ha]
        congr 1
        simp only [mul_zero, Real.exp_zero]
        have he : -a = 1/2-s := by dsimp [a]; ring
        rw [← he, div_neg]
        ring
  have hexp (ω : Ω) : ENNReal.ofReal (Real.exp (s*X ω)) =
      ENNReal.ofReal (Real.exp (s*X ω)-1) + 1 := by
    have h := Real.one_le_exp (mul_nonneg hs (hn ω))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr h) zero_le_one, sub_add_cancel]
  simp_rw [hexp]
  rw [lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one, hl]
  have hfrac : 2*s/(1/2-s) ≤ 6*s := by
    apply (div_le_iff₀ (by linarith : 0 < 1/2-s)).mpr
    nlinarith [mul_nonneg hs (show 0 ≤ 1/8-s by linarith)]
  have hreal : 2*s/(1/2-s) + 1 ≤ Real.exp (6*s) := by linarith [Real.add_one_le_exp (6*s)]
  refine (add_le_add_left hbound _).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add
    (div_nonneg (by positivity) (by linarith : 0 ≤ 1/2-s)) zero_le_one]
  exact ENNReal.ofReal_le_ofReal hreal

end Diffuse
