module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Joined.PriceDirectionSupport

@[expose] public section

/-! A dimension-uniform slab bound for the random section (§4.1). -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

noncomputable section

namespace Diffuse

private theorem stdGaussian_norm_second (n : ℕ) :
    Integrable (fun x : Vec n => ‖x‖^2) (stdGaussian (Vec n)) ∧
      (∫ x : Vec n, ‖x‖^2 ∂stdGaussian (Vec n)) = n := by
  let γ := stdGaussian (Vec n)
  have hcoord (i : Fin n) : HasLaw (fun x : Vec n => x i) (gaussianReal 0 1) γ := by
    have h := bridgeDirection_gaussian (EuclideanSpace.single i 1) (by simp)
    have hh : HasLaw (fun x => inner ℝ (EuclideanSpace.single i 1) x) (gaussianReal 0 1) γ :=
      ⟨h.measurable.aemeasurable,h.map_eq⟩
    simpa [EuclideanSpace.inner_single_left] using hh
  have hbaseInt : Integrable (fun y : ℝ => y^2) (gaussianReal 0 1) := by
    exact (memLp_two_iff_integrable_sq (by fun_prop)).mp (memLp_id_gaussianReal 2)
  have hbase : (∫ y : ℝ, y^2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at h
    simp only [id_eq,integral_id_gaussianReal,sub_zero,NNReal.coe_one] at h
    exact h
  have hi (i : Fin n) : Integrable (fun x : Vec n => (x i)^2) γ :=
    (hcoord i).integrable_fun_comp hbaseInt
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have h (i : Fin n) : (∫ x : Vec n, (x i)^2 ∂γ) = 1 :=
    ((hcoord i).integral_comp (f := fun y => y^2) (by fun_prop)).trans hbase
  simp [h]

private theorem normal_slab_bound (a : ℝ) (ha : 0 ≤ a) :
    (gaussianReal 0 1).real {x | |x| ≤ a} ≤ 2*a := by
  have hset : {x : ℝ | |x| ≤ a} = Icc (-a) a := by ext x; exact (abs_le : |x| ≤ a ↔ -a ≤ x ∧ x ≤ a)
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    have hπ : (1 : ℝ) ≤ Real.sqrt (2*Real.pi) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    have hp : (Real.sqrt (2*Real.pi))⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr hπ
    have he : Real.exp (-(x^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have heq : gaussianPDFReal 0 1 x = (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(x^2/2)) := by
      simp [gaussianPDFReal_def,neg_div]
    rw [heq]
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) hp).trans he
  rw [hset,measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal]
  · calc
      _ ≤ ∫ _x in Icc (-a) a, (1 : ℝ) :=
        setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
          (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc (fun x _ => hpdf x)
      _ = _ := by
        simp only [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,Real.volume_Icc]
        rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ a - -a)]
        ring
  · exact integral_nonneg (gaussianPDFReal_nonneg _ _)

/-- The Gaussian normalization introduces a controllable tail loss.
The slab itself costs at most its width times a fixed density bound. -/
theorem priceSphereLaw_scaled_slab {n : ℕ} (hn : 0 < n) (v : Vec n) (hv : ‖v‖ = 1)
    (a R : ℝ) (ha : 0 ≤ a) (hR : 0 < R) :
    (priceSphereLaw n).real {x | |Real.sqrt n * ⟪v,x⟫| ≤ a} ≤ 2*(a*R)+1/R^2 := by
  let γ := stdGaussian (Vec n)
  let U := {g : Vec n | |Real.sqrt n * ⟪v,sphereNormalize g⟫| ≤ a}
  let A := {g : Vec n | |⟪v,g⟫| ≤ a*R}
  let B := {g : Vec n | R^2*n ≤ ‖g‖^2}
  have hset : U ⊆ A ∪ B := by
    intro g hg
    by_cases hB : g ∈ B
    · exact Or.inr hB
    left
    by_cases hzero : g = 0
    · simp [A,hzero,mul_nonneg ha hR.le]
    have hg₀ : 0 < ‖g‖ := norm_pos_iff.mpr hzero
    have hN : 0 < (n:ℝ) := by exact_mod_cast hn
    have hsN : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hN
    have htail : ‖g‖ ≤ R*Real.sqrt n := by
      have hh : ‖g‖^2 ≤ R^2*n := le_of_not_ge hB
      have he : (R*Real.sqrt (n:ℝ))^2 = R^2*n := by rw [mul_pow,Real.sq_sqrt hN.le]
      exact le_of_sq_le_sq (he ▸ hh) (by positivity)
    change |Real.sqrt n*⟪v,sphereNormalize g⟫| ≤ a at hg
    rw [sphereNormalize,real_inner_smul_right,abs_mul,abs_of_nonneg hsN.le,
      abs_mul,abs_of_nonneg (inv_nonneg.mpr hg₀.le),← mul_assoc] at hg
    rw [mul_right_comm (Real.sqrt (n:ℝ)),← div_eq_mul_inv] at hg
    have hh := (div_le_iff₀ hg₀).mp hg
    change |⟪v,g⟫| ≤ a*R
    have h := hh.trans (mul_le_mul_of_nonneg_left htail ha)
    exact (mul_le_mul_iff_right₀ hsN).mp (by nlinarith only [h])
  have hA : γ.real A ≤ 2*(a*R) := by
    have hp := bridgeDirection_gaussian v hv
    have h := normal_slab_bound (a*R) (mul_nonneg ha hR.le)
    rw [← hp.map_eq, Measure.real, Measure.map_apply hp.measurable
      (measurableSet_le (by fun_prop) measurable_const)] at h
    exact h
  have hB : γ.real B ≤ 1/R^2 := by
    obtain ⟨hi,he⟩ := stdGaussian_norm_second n
    have h := mul_meas_ge_le_integral_of_nonneg (μ := γ) (ae_of_all _ fun g => sq_nonneg ‖g‖)
      hi (R^2*(n:ℝ))
    change R^2*(n:ℝ)*γ.real B ≤ _ at h
    rw [he] at h
    apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
    exact (mul_le_mul_iff_right₀ (show (0:ℝ) < n by exact_mod_cast hn)).mp (by nlinarith only [h])
  have hm : (priceSphereLaw n).real {x | |Real.sqrt n * ⟪v,x⟫| ≤ a} = γ.real U := by
    rw [priceSphereLaw,Measure.real,Measure.map_apply (sphereNormalize_measurable _) (measurableSet_le
      (by fun_prop) measurable_const)]
    rfl
  rw [hm]
  exact (measureReal_mono hset).trans ((measureReal_union_le _ _).trans (add_le_add hA hB))

end Diffuse
