module

public import Joined.G4GaussianTransfer
public import Joined.PoissonGaussianPart
public import Joined.SectionHalfspaceMoment

@[expose] public section

/-! A secant estimate in standardized Gaussian coordinates, uniform even
when the Gaussian part of the test has small variance. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology RealInnerProductSpace
noncomputable section

namespace Diffuse

private theorem section_standard_pdf_difference (x y : ℝ) :
    |gaussianPDFReal 0 1 x-gaussianPDFReal 0 1 y| ≤
      (Real.sqrt (2*Real.pi))⁻¹*|x-y| := by
  let C := (Real.sqrt (2*Real.pi))⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  let f := gaussianPDFReal 0 1
  have hf (z : ℝ) : f z = C*Real.exp (-(z^2)/2) := by
    simp only [f,C,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,neg_div]
  have hd (z : ℝ) : HasDerivAt f (C*(-z*Real.exp (-(z^2)/2))) z := by
    rw [show f = _ from funext hf]
    have hf₁ : HasDerivAt (fun y : ℝ => -(y^2)/2) (-z) z := by
      have hx := ((hasDerivAt_pow 2 z).neg).div_const 2
      convert hx using 1
      norm_num
      ring
    have hx := hf₁.exp.const_mul C
    simpa only [mul_comm (-z)] using hx
  have hb (z : ℝ) : ‖C*(-z*Real.exp (-(z^2)/2))‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg hC,abs_of_pos (Real.exp_pos _)]
    apply mul_le_of_le_one_right hC
    rw [neg_div,Real.exp_neg,mul_inv_le_iff₀ (Real.exp_pos _),one_mul]
    have hh := Real.add_one_le_exp (z^2/2)
    have hz : |z| ≤ z^2/2+1 := by
      nlinarith only [sq_nonneg (|z|-1),sq_abs z]
    exact hz.trans hh
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun z _ => (hd z).differentiableAt)
    (fun z _ => by rw [(hd z).deriv]; exact hb z) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

private theorem section_test_mass_mixture {T : Type*} [Fintype T] [MeasurableSpace T]
    [DiscreteMeasurableSpace T] {M : ℕ}
    (π : PMF T) (z : T → ℝ) (v : Vec M) (hv : ‖v‖ ≠ 0) (a : ℝ) :
    (π.toMeasure.prod (stdGaussian (Vec M))).real (sectionTestSet z v a) =
      ∑ τ, (π τ).toReal*cdf (gaussianReal 0 1) ((a-z τ)/‖v‖) := by
  let γ := stdGaussian (Vec M)
  let H := sectionTestSet z v a
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.mp hv)
  have hE := sectionTestSet_measurable z Measurable.of_discrete v a
  have hmap : γ.map (innerSL ℝ e) = gaussianReal 0 1 := by
    change (stdGaussian (Vec M)).map (innerSL ℝ e) = _
    rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,
      variance_dual_stdGaussian,innerSL_apply_norm,he]
    norm_num
  have hs (τ : T) : Prod.mk τ ⁻¹' H = (innerSL ℝ e) ⁻¹' Iic ((a-z τ)/‖v‖) := by
    ext g
    change z τ+⟪v,g⟫ ≤ a ↔ ⟪‖v‖⁻¹ • v,g⟫ ≤ (a-z τ)/‖v‖
    rw [real_inner_smul_left,← div_eq_inv_mul,
      div_le_div_iff_of_pos_right (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))]
    constructor <;> intro h <;> linarith only [h]
  have h (τ : T) : γ.real (Prod.mk τ ⁻¹' H) = cdf (gaussianReal 0 1) ((a-z τ)/‖v‖) := by
    rw [hs,← hmap,cdf_eq_real,measureReal_def,measureReal_def,
      Measure.map_apply (innerSL ℝ e).continuous.measurable measurableSet_Iic]
  have hP : (π.toMeasure.prod γ).real H = ∫ τ, γ.real (Prod.mk τ ⁻¹' H) ∂π.toMeasure := by
    rw [measureReal_def,Measure.prod_apply hE]
    exact (integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)).symm
  rw [hP,integral_fintype Integrable.of_finite]
  simp only [h,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),measureReal_def,smul_eq_mul]

theorem section_test_moment_secant {T : Type*} [Fintype T] [MeasurableSpace T]
    [DiscreteMeasurableSpace T] {M : ℕ} (π : PMF T) (z : T → ℝ) (v : Vec M)
    (hv : ‖v‖ ≠ 0) (h : ℝ) (hh : 0 < h) :
    let Q := π.toMeasure.prod (stdGaussian (Vec M))
    let F (x : ℝ) := Q.real (sectionTestSet z v x)
    let m := ∫ x in sectionTestSet z v 0, x.2 ∂Q
    |(F (h*‖v‖)-F 0)/h + ⟪‖v‖⁻¹ • v,m⟫| ≤ (Real.sqrt (2*Real.pi))⁻¹*h := by
  intro Q F m
  let e := ‖v‖⁻¹ • v
  let C := (Real.sqrt (2*Real.pi))⁻¹
  have he : ‖e‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.mp hv)
  let D (x : ℝ) := cdf (gaussianReal 0 1) x
  let d (x : ℝ) := gaussianPDFReal 0 1 x
  have hD (x : ℝ) : HasDerivAt D (d x) x := by
    simp only [D,cdf_eq_real]
    exact gaussian_tail_derivative 1 one_ne_zero x
  have hsec (b : ℝ) : |(D (b+h)-D b)/h-d b| ≤ C*h := by
    obtain ⟨c,hc,hm⟩ := exists_deriv_eq_slope (f := D) (a := b) (b := b+h)
      (by linarith only [hh]) (fun x _ => (hD x).continuousAt.continuousWithinAt)
      (fun x _ => (hD x).differentiableAt.differentiableWithinAt)
    have heq : d c = (D (b+h)-D b)/h := by rw [← (hD c).deriv,hm,add_sub_cancel_left]
    rw [← heq]
    have hd := section_standard_pdf_difference c b
    rw [abs_of_nonneg (sub_nonneg.mpr hc.1.le)] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (by linarith only [hc.2]) (by positivity))
  have hsum : ∑ τ : T, (π τ).toReal = 1 := by
    have h := integral_fintype (μ := π.toMeasure) (f := fun _ => (1:ℝ)) Integrable.of_finite
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),smul_eq_mul,mul_one] using h.symm
  have hM : m = -(∑ τ, (π τ).toReal*d ((0-z τ)/‖v‖)) • e :=
    section_test_first_moment π z v hv 0
  change |(F (h*‖v‖)-F 0)/h + ⟪e,m⟫| ≤ C*h
  rw [hM,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
  have hF (a : ℝ) : F a = ∑ τ, (π τ).toReal*D ((a-z τ)/‖v‖) :=
    section_test_mass_mixture π z v hv a
  rw [hF,hF,← Finset.sum_sub_distrib,Finset.sum_div,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  have hEq (τ : T) : (h*‖v‖-z τ)/‖v‖ = (0-z τ)/‖v‖+h := by
    field_simp
    ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ τ, (π τ).toReal*(C*h) := Finset.sum_le_sum fun τ _ => by
      rw [hEq,← mul_sub, mul_div_assoc,← mul_neg,← mul_add,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,
        ← sub_eq_add_neg]
      exact mul_le_mul_of_nonneg_left (hsec _) ENNReal.toReal_nonneg
    _ = C*h := by rw [← Finset.sum_mul,hsum,one_mul]

end Diffuse
