module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Window.Pairs

private theorem gaussian_second (p : ℝ≥0) :
    Integrable (fun x : ℝ => x^2) (gaussianReal 0 p) ∧
    (∫ x : ℝ, x^2 ∂gaussianReal 0 p) = (p : ℝ) := by
  constructor
  · exact (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  · have h := variance_fun_id_gaussianReal (μ := 0) (v := p)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa using h

theorem triple_fourier_moments (p h : ℝ≥0) (r s : ℝ) :
    let μ := (gaussianReal 0 p).prod (gaussianReal 0 h)
    let f (w : ℝ × ℝ) := r*w.1+s*w.2
    let L := 2 * (r^2 * (p : ℝ) + s^2 * (h : ℝ))
    Integrable (fun w => f w ^ 2) μ ∧ (∫ w, f w ^ 2 ∂μ) ≤ L ∧
      Integrable (fun w => |f w|) μ ∧ (∫ w, |f w| ∂μ) ≤ 1+L := by
  intro μ f L
  let u (w : ℝ × ℝ) := r^2*w.1^2
  let v (w : ℝ × ℝ) := s^2*w.2^2
  have hu : Integrable u μ := ((gaussian_second p).1.comp_fst _).const_mul _
  have hv : Integrable v μ := ((gaussian_second h).1.comp_snd _).const_mul _
  have hle (w : ℝ × ℝ) : f w^2 ≤ 2*(u w + v w) := by
    unfold f u v
    nlinarith only [sq_nonneg (r*w.1-s*w.2)]
  have hi : Integrable (fun w => f w ^ 2) μ :=
    ((hu.add hv).const_mul (2 : ℝ)).mono' (by unfold f; fun_prop)
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle w)
  have he : (∫ w, f w^2 ∂μ) ≤ L := by
    refine (integral_mono hi ((hu.add hv).const_mul (2 : ℝ)) hle).trans_eq ?_
    rw [integral_const_mul, integral_add' hu hv]
    unfold μ u v L
    rw [integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ => x^2), integral_fun_snd (fun x : ℝ => x^2),
      (gaussian_second p).2, (gaussian_second h).2]
    simp
  have hi' : Integrable (fun w => 1 + f w^2) μ := (integrable_const _).add hi
  have hle' (w) : |f w| ≤ 1 + f w^2 := by nlinarith [sq_abs (f w)]
  have hj : Integrable (fun w => |f w|) μ :=
    hi'.mono' (by unfold f; fun_prop) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_abs]; exact hle' w)
  refine ⟨hi, he, hj, (integral_mono hj hi' hle').trans ?_⟩
  rw [integral_add (integrable_const _) hi]
  simpa using add_le_add (le_refl (1 : ℝ)) he

end Window.Pairs
