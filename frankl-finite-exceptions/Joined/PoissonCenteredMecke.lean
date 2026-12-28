module

public import Joined.PoissonAddedJump
public import Joined.PoissonCompoundMecke

@[expose] public section

/-! Centered compound-Poisson integration by parts. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Diffuse

theorem poisson_compound_mark_integrable (r : ℝ≥0) (Q : ProbabilityMeasure ℝ)
    (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0) :
    Integrable (fun x : ℝ => x) (poissonCompound r Q : Measure ℝ) := by
  have h (t : ℝ) : Integrable (fun w : ℝ => Real.exp (t*w)) (Q : Measure ℝ) := by
    apply (integrable_const (Real.exp |t|)).mono' (by fun_prop)
    filter_upwards [mem_ae_iff.mpr hQ] with w hw
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg t) (abs_le.mpr hw)))
  have hi := integrable_pow_of_integrable_exp_mul (X := id) (by norm_num : (1:ℝ) ≠ 0)
    (poissonCompound_mgf r Q 1 (h 1)).1 (poissonCompound_mgf r Q (-1) (h (-1))).1 1
  simpa only [id_eq,pow_one] using hi

theorem poisson_compound_centered_mecke (r : ℝ≥0) (Q : ProbabilityMeasure ℝ)
    (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0)
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    let P : Measure ℝ := poissonCompound r Q
    (∫ x, (x-poissonAddedMean r Q)*f x ∂P) =
      (r:ℝ)*∫ w, w*((∫ x, f (x+w) ∂P)-(∫ x,f x ∂P)) ∂(Q : Measure ℝ) := by
  intro P
  let g (w : ℝ) := ∫ x, f (x+w) ∂P
  let p := ∫ x, f x ∂P
  have hp : |p| ≤ B := by
    have hi := norm_integral_le_of_norm_le_const (μ := P) (f := f) (ae_of_all _ hB)
    simpa only [p,Real.norm_eq_abs,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using hi
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hQ' : Integrable (fun w : ℝ => w) (Q : Measure ℝ) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [mem_ae_iff.mpr hQ] with w hw
    exact abs_le.mpr hw
  have hIm : Integrable (fun w => w*g w) (Q : Measure ℝ) := by
    have hm : Measurable g := (show Measurable (fun q : ℝ × ℝ => f (q.2+q.1)) from
      hf.comp (by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable
    apply (hQ'.norm.const_mul B).mono' (measurable_id.mul hm).aestronglyMeasurable
    exact ae_of_all _ fun w => by
      have hi := norm_integral_le_of_norm_le_const (μ := P) (f := fun x => f (x+w))
        (ae_of_all _ fun x => hB (x+w))
      have hg : ‖g w‖ ≤ B := by
        simpa only [g,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using hi
      change ‖w*g w‖ ≤ B*‖w‖
      rw [norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left hg (norm_nonneg _)
  have hx : Integrable (fun x => x*f x) P := by
    apply ((poisson_compound_mark_integrable r Q hQ).norm.const_mul B).mono'
      (show Measurable (fun x : ℝ => x*f x) from measurable_id.mul hf).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖x*f x‖ ≤ B*‖x‖
      rw [norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
  have hF : Integrable f P := (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB)
  have hm : (∫ x, x*f x ∂P) = (r:ℝ)*∫ z, z*g z ∂(Q : Measure ℝ) := by
    have hh := poisson_compound_mecke r Q hQ f hf B hB
    have he (z : ℝ) : (∫ x, f (z+x) ∂(poissonCompound r Q : Measure ℝ)) = g z := by
      change _ = ∫ x, f (x+z) ∂P
      simp_rw [add_comm z]
      rfl
    simp_rw [he] at hh
    exact hh
  have he : (fun x => (x-poissonAddedMean r Q)*f x) =
      (fun x => x*f x-poissonAddedMean r Q*f x) := by funext x; ring
  rw [he,integral_sub hx (hF.const_mul _),integral_const_mul,hm]
  change _ = (r:ℝ)*∫ w, w*(g w-p) ∂(Q : Measure ℝ)
  simp_rw [mul_sub]
  rw [integral_sub hIm (hQ'.mul_const p),integral_mul_const]
  unfold poissonAddedMean p
  ring

end Diffuse
