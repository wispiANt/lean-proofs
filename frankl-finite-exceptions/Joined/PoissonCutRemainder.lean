module

public import Mathlib.MeasureTheory.Function.L2Space
public import Joined.PoissonCutComponents
public import Joined.PoissonLawExistence

@[expose] public section

/-! A cut cannot increase the first absolute moment of an independent component. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace Diffuse

theorem poisson_jump_memLp_two (κ : Measure ℝ) (P : ProbabilityMeasure ℝ)
    (hP : IsJumpLaw κ P) : MemLp (fun x : ℝ => x) 2 (P : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  exact integrable_pow_of_integrable_exp_mul (X := id) (by norm_num : (1:ℝ) ≠ 0)
    (hP 1).1 (hP (-1)).1 2

theorem poisson_cut_first_abs_le (R Q : ProbabilityMeasure ℝ) (b : ℝ)
    (hR : MemLp (fun x : ℝ => x) 2 (R : Measure ℝ)) :
    |poissonCutFirst R Q b| ≤ Real.sqrt (∫ x, x^2 ∂(R : Measure ℝ)) := by
  let p := (R : Measure ℝ)
  let q := (Q : Measure ℝ)
  let f (z : ℝ × ℝ) := if z.1+z.2 ≤ b then z.1 else 0
  have hR₁ : Integrable (fun x : ℝ => x) p := hR.integrable (by norm_num)
  have hf : Integrable f (p.prod q) := by
    change Integrable ({z : ℝ × ℝ | z.1+z.2 ≤ b}.indicator Prod.fst) (p.prod q)
    exact (hR₁.comp_fst q).indicator (measurableSet_le (by fun_prop) measurable_const)
  have h₁ : (∫ z, |f z| ∂p.prod q) ≤ ∫ z : ℝ × ℝ, |z.1| ∂p.prod q := by
    apply integral_mono hf.abs (hR₁.abs.comp_fst q)
    intro z
    dsimp only [f]
    split <;> simp
  have hp : (∫ z : ℝ × ℝ, |z.1| ∂p.prod q) = ∫ x, |x| ∂p := by
    rw [integral_prod _ (hR₁.abs.comp_fst q)]
    simp
  rw [← show ENNReal.ofReal 2 = 2 by norm_num] at hR
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := p) Real.HolderConjugate.two_two hR
    (memLp_const (1:ℝ) : MemLp (fun _ : ℝ => (1:ℝ)) (ENNReal.ofReal 2) p)
  change ∫ a : ℝ, ‖a‖ * ‖(1:ℝ)‖ ∂p ≤ _ at h
  simp only [norm_one,mul_one,Real.norm_eq_abs,Real.rpow_ofNat,one_pow,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,
    sq_abs,← Real.sqrt_eq_rpow,Real.sqrt_one,mul_one] at h
  rw [poissonCutFirst_eq]
  exact (abs_integral_le_integral_abs (f := f) (μ := p.prod q)).trans (h₁.trans (hp.le.trans h))

end Diffuse
