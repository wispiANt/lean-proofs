module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Joined.PriceCoordinateJacobian

@[expose] public section

/-! Radial form of the product Gaussian density in orthogonal coordinates. -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

def priceProductNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, (x i)^2)

def priceGaussianFactor : ℝ := (Real.sqrt (2*Real.pi))⁻¹

theorem price_productNorm_measurable (n : ℕ) : Measurable (priceProductNorm : (Fin n → ℝ) → ℝ) := by
  unfold priceProductNorm
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)

theorem price_productNorm_sq {n : ℕ} (x : Fin n → ℝ) :
    priceProductNorm x ^ 2 = ∑ i, (x i)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem price_productNorm_smul {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    priceProductNorm (r • x) = |r| * priceProductNorm x := by
  unfold priceProductNorm
  simp_rw [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs]

set_option maxHeartbeats 1100000 in
theorem price_standard_product_density (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ENNReal.ofReal (priceGaussianFactor^n * Real.exp (-(priceProductNorm x)^2/2))) := by
  let g := gaussianPDFReal 0 1
  have hg : Integrable g := integrable_gaussianPDFReal _ _
  have hg₀ (t : ℝ) : 0 ≤ g t := gaussianPDFReal_nonneg _ _ _
  have hprod (x : Fin n → ℝ) : (∏ i, g (x i)) =
      priceGaussianFactor^n * Real.exp (-(priceProductNorm x)^2/2) := by
    have he (t : ℝ) : g t = priceGaussianFactor * Real.exp (-(t^2)/2) := by
      simp only [g,gaussianPDFReal_def,sub_zero,NNReal.coe_one,mul_one,priceGaussianFactor,neg_div]
    simp_rw [he]
    rw [prod_mul_distrib,← Real.exp_sum,prod_const,card_univ,Fintype.card_fin,price_productNorm_sq]
    congr 2
    rw [← sum_div,sum_neg_distrib]
  rw [show (fun x : Fin n → ℝ => ENNReal.ofReal (priceGaussianFactor^n*Real.exp (-(priceProductNorm x)^2/2))) =
      (fun x => ENNReal.ofReal (∏ i, g (x i))) from funext fun x => congrArg ENNReal.ofReal (hprod x).symm]
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS),volume_pi]
  let f (i : Fin n) := (S i).indicator g
  have hf (i : Fin n) : Integrable (f i) := hg.indicator (hS i)
  have hp : Integrable (fun x : Fin n → ℝ => ∏ i, f i (x i))
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) := Integrable.fintype_prod hf
  have hInd (x : Fin n → ℝ) :
      (Set.univ.pi S).indicator (fun y => ENNReal.ofReal (∏ i, g (y i))) x =
        ENNReal.ofReal (∏ i, f i (x i)) := by
    by_cases hx : x ∈ Set.univ.pi S
    · rw [indicator_of_mem hx]
      congr 1
      apply prod_congr rfl
      intro i _
      exact (indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · have hx' : ∃ i, x i ∉ S i := by simpa only [mem_univ_pi,not_forall] using hx
      obtain ⟨i,hi⟩ := hx'
      have hh : f i (x i) = 0 := indicator_of_notMem hi _
      rw [indicator_of_notMem hx,prod_eq_zero (Finset.mem_univ i) hh,ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hS)]
  simp_rw [hInd]
  rw [← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun x =>
    prod_nonneg fun i _ => indicator_nonneg (fun t _ => hg₀ t) _),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply prod_congr rfl
    intro i _
    rw [show f i = (S i).indicator g from rfl,integral_indicator (hS i),
      gaussianReal_apply_eq_integral 0 one_ne_zero (S i)]
  · intro i _
    exact integral_nonneg (indicator_nonneg (fun t _ => hg₀ t))

end Diffuse
