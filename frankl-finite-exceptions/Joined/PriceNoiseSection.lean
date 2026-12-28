module

public import Mathlib.MeasureTheory.Integral.Pi
public import Joined.PriceNoiseBounds

@[expose] public section

/-! The correlated Gaussian pair supplied by two directions in a
random section. -/

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace Diffuse.PriceNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Two linear combinations of the same independent standard
vectors form a standard pair when the coefficient norms are one. -/
theorem isPair_section {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∑ i, (a i)^2 = 1) (hb : ∑ i, (b i)^2 = 1) :
    IsPair (Measure.pi (fun _ : Fin n => stdGaussian E))
      (fun z => ∑ i, a i • z i) (fun z => ∑ i, b i • z i) (∑ i, a i*b i) := by
  refine ⟨?_,?_,fun u v => ?_⟩
  · exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_smul (a i)
  · exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_smul (b i)
  have he (z : Fin n → E) :
      ⟪∑ i, a i • z i,u⟫ + ⟪∑ i, b i • z i,v⟫ =
        ∑ i, ⟪z i,a i • u + b i • v⟫ := by
    simp only [sum_inner,inner_add_right,real_inner_smul_left,real_inner_smul_right,Finset.sum_add_distrib]
  simp_rw [he,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun i (x : E) =>
    Complex.exp (((⟪x,a i • u+b i • v⟫ : ℝ) : ℂ)*Complex.I))]
  simp_rw [charFun_shift]
  rw [← Complex.exp_sum]
  congr 1
  have hnorm (i : Fin n) : ‖a i • u+b i • v‖^2 =
      ((a i)^2*‖u‖^2+(b i)^2*‖v‖^2) + (a i*b i)*(2*⟪u,v⟫) := by
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
    ring
  have hsum : (∑ i, ‖a i • u+b i • v‖^2) =
      ‖u‖^2+‖v‖^2+2*(∑ i,a i*b i)*⟪u,v⟫ := by
    simp only [hnorm,Finset.sum_add_distrib,← Finset.sum_mul,ha,hb,one_mul]
    ring
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_neg_distrib]
  congr 2
  exact_mod_cast hsum

end Diffuse.PriceNoise
