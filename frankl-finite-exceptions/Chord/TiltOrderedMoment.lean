module

public import Chord.TiltCovariance
public import Chord.TiltDerivative

@[expose] public section

/-! Ordered-pair expressions for the variance and the derivative of
the centered moment generating function. -/

open MeasureTheory ProbabilityTheory

namespace Chord

theorem integral_ordered_sq_eq_variance (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1)
    {m : ℝ} (hm : (∫ y, y ∂μ) = m) :
    (∫ p in {p : ℝ × ℝ | p.2 < p.1}, (p.1-p.2)^2 ∂μ.prod μ) =
      ∫ y, (y-m)^2 ∂μ := by
  have hy : Integrable (fun y : ℝ => y) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hμ.mono fun _ hy => hy.1) (hμ.mono fun _ hy => hy.2)
  have hyy : Integrable (fun y : ℝ => y*y) μ := hy.mono_nonneg
    (measurable_id.mul measurable_id).aestronglyMeasurable
    (ae_of_all _ fun _ => mul_self_nonneg _) (hμ.mono fun _ h => mul_le_of_le_one_left h.1 h.2)
  have heq := integral_ordered_pair_covariance μ (fun y => y) (fun _ => 1)
    hy (integrable_const 1) hyy (by simpa using hy)
  have he : (fun y : ℝ => (y-m)^2) = fun y => y*y - (2*m)*y + m*m := by
    funext y
    ring
  have hsub : Integrable (fun y : ℝ => y*y-2*m*y) μ := hyy.sub (hy.const_mul _)
  have hmid : (∫ y, y*y-2*m*y ∂μ) = (∫ y, y*y ∂μ) - (2*m)*m := by
    rw [integral_sub hyy (hy.const_mul (2*m)), integral_const_mul, hm]
  rw [he, integral_add hsub (integrable_const _), hmid, integral_const, probReal_univ, one_smul]
  simp only [mul_one, one_mul] at heq
  rw [integral_const, probReal_univ, one_smul, mul_one, hm] at heq
  have hsq (p : ℝ × ℝ) : (p.1-p.2)^2 = (p.1-p.2)*(p.1-p.2) := by ring
  simp_rw [hsq]
  rw [← heq]
  ring

theorem hasDerivAt_centered_mgf_ordered (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1)
    {m : ℝ} (hm : (∫ y, y ∂μ) = m) (s : ℝ) :
    HasDerivAt (mgf (fun y => y-m) μ)
      (∫ p in {p : ℝ × ℝ | p.2 < p.1},
        (p.1-p.2)*(Real.exp (s*(p.1-m)) - Real.exp (s*(p.2-m))) ∂μ.prod μ) s := by
  let F (y : ℝ) := Real.exp (s*(y-m))
  have hbound : ∀ᵐ y ∂μ, |y-m| ≤ 1+|m| := by
    filter_upwards [hμ] with y hy
    apply (abs_sub y m).trans
    rw [abs_of_nonneg hy.1]
    linarith only [hy.2]
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hFi : Integrable F μ := integrable_exp_of_ae_bounded
    (by fun_prop : Measurable (fun y : ℝ => y-m)).aemeasurable hbound s
  have hFy : Integrable (fun y => y*F y) μ :=
    hFi.mono_nonneg (measurable_id.mul hF).aestronglyMeasurable
      (hμ.mono fun _ h => mul_nonneg h.1 (Real.exp_pos _).le)
      (hμ.mono fun _ h => mul_le_of_le_one_left (Real.exp_pos _).le h.2)
  have hy : Integrable (fun y : ℝ => y) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hμ.mono fun _ hy => hy.1) (hμ.mono fun _ hy => hy.2)
  have hcov := integral_ordered_pair_covariance μ F (fun _ => 1)
    hFi (integrable_const 1) hFy (by simpa using hy)
  simp only [mul_one, one_mul] at hcov
  rw [integral_const, probReal_univ, one_smul, mul_one, hm] at hcov
  have hd := hasDerivAt_mgf_of_ae_bounded
    (by fun_prop : Measurable (fun y : ℝ => y-m)).aemeasurable hbound s
  have he : (fun y => (y-m)*F y) = fun y => y*F y - m*F y := by
    funext y
    ring
  change HasDerivAt _ (∫ y, (y-m)*F y ∂μ) s at hd
  rw [he, integral_sub hFy (hFi.const_mul _), integral_const_mul, mul_comm m, hcov] at hd
  exact hd

end Chord
