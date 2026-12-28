module

public import Joined.PriceSectionVariance

@[expose] public section

/-! The first two moments of bounded observables on a random section. -/

open Filter Set Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ProbabilityTheory ENNReal

noncomputable section

namespace Diffuse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def priceSectionAverage {n : ℕ} (φ : E → ℝ) (g : Fin n → E) : ℝ :=
  ∫ x, φ (priceSectionValue x g) ∂priceSphereLaw n

theorem priceSectionAverage_bounded {n : ℕ} (φ : E → ℝ) (hφ : Measurable φ)
    (B : ℝ) (hB : ∀ x, |φ x| ≤ B) :
    Measurable (priceSectionAverage (n := n) φ) ∧
      ∀ g, |priceSectionAverage (n := n) φ g| ≤ B := by
  have hm : Measurable (fun p : (Fin n → E) × Vec n => φ (priceSectionValue p.2 p.1)) :=
    hφ.comp priceSection_measurable
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro g
  change ‖∫ x, φ (priceSectionValue x g) ∂priceSphereLaw n‖ ≤ B
  have hi := norm_integral_le_of_norm_le_const (μ := priceSphereLaw n)
    (f := fun x => φ (priceSectionValue x g)) (ae_of_all _ fun x => hB (priceSectionValue x g))
  simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using hi

theorem priceSectionAverage_expectation {n : ℕ} (hn : 0 < n) (φ : E → ℝ) (hφ : Measurable φ)
    (B : ℝ) (hB : ∀ x, |φ x| ≤ B) :
    (∫ g, priceSectionAverage (n := n) φ g ∂Measure.pi (fun _ : Fin n => stdGaussian E)) =
      ∫ x, φ x ∂stdGaussian E := by
  let μ := Measure.pi (fun _ : Fin n => stdGaussian E)
  let σ := priceSphereLaw n
  let F (p : (Fin n → E) × Vec n) := φ (priceSectionValue p.2 p.1)
  have hM : Measurable F := hφ.comp priceSection_measurable
  have hI : Integrable F (μ.prod σ) := by
    apply (integrable_const B).mono' hM.aestronglyMeasurable
    exact ae_of_all _ fun p => hB (priceSectionValue p.2 p.1)
  have hγ : Integrable φ (stdGaussian E) :=
    (integrable_const B).mono' hφ.aestronglyMeasurable (ae_of_all _ hB)
  change (∫ g, ∫ x, F (g,x) ∂σ ∂μ) = _
  rw [← integral_prod F hI,integral_prod_symm F hI]
  calc
    _ = ∫ _x : Vec n, (∫ z, φ z ∂stdGaussian E) ∂σ := by
      apply integral_congr_ae
      filter_upwards [priceSphereLaw_ae_unit hn] with x hx
      have hLaw := (priceSection_pair (E := E) x x hx hx).fst
      change (∫ g, φ (priceSectionValue x g) ∂μ) = _
      rw [← integral_map hLaw.measurable.aemeasurable hφ.aestronglyMeasurable,hLaw.map_eq]
    _ = _ := by simp [σ]

theorem priceSectionAverage_variance {n : ℕ} (hn : 0 < n) (φ : E → ℝ) (hφ : Measurable φ)
    (B : ℝ) (hB : ∀ x, |φ x| ≤ B) :
    variance (priceSectionAverage (n := n) φ) (Measure.pi (fun _ : Fin n => stdGaussian E)) ≤
      (∫ x, φ x^2 ∂stdGaussian E)*Real.sqrt (1/n) := by
  let μ := Measure.pi (fun _ : Fin n => stdGaussian E)
  let γ := stdGaussian E
  let m := ∫ x, φ x ∂γ
  have hφI : Integrable φ γ := (integrable_const B).mono' hφ.aestronglyMeasurable
    (ae_of_all _ hB)
  have hφ₂ : Integrable (fun x => φ x^2) γ := by
    refine (integrable_const (B^2)).mono' (by fun_prop) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (φ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have hCenter : ∫ x, φ x - m ∂γ = 0 := by
    rw [integral_sub hφI (integrable_const m),integral_const]
    simp [γ,m]
  have hC (x : E) : |φ x-m| ≤ B+|m| := (abs_sub _ _).trans (add_le_add (hB x) le_rfl)
  have h := price_section_scalar_variance hn (fun x => φ x-m) (hφ.sub measurable_const)
    (B+|m|) (le_trans (abs_nonneg _) (hC 0)) hC hCenter
  have hAvg (g : Fin n → E) :
      (∫ x, (φ (priceSectionValue x g)-m) ∂priceSphereLaw n) = priceSectionAverage φ g-m := by
    have hg : Integrable (fun x => φ (priceSectionValue x g)) (priceSphereLaw n) := by
      refine (integrable_const B).mono' (hφ.comp (priceSection_measurable.comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
      exact ae_of_all _ fun _ => hB _
    rw [integral_sub hg (integrable_const m),integral_const]
    simp [priceSectionAverage]
  simp_rw [hAvg] at h
  rw [variance_eq_integral (priceSectionAverage_bounded φ hφ B hB).1.aemeasurable,
    priceSectionAverage_expectation hn φ hφ B hB]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have he (x : E) : (φ x-m)^2 = φ x^2 - 2*m*φ x+m^2 := by ring
  simp_rw [he]
  have hSub : Integrable (fun x => φ x^2 - 2*m*φ x) γ := hφ₂.sub (hφI.const_mul _)
  change (∫ x, φ x^2 - 2*m*φ x+m^2 ∂γ) ≤ _
  rw [integral_add hSub (integrable_const _),integral_sub hφ₂ (hφI.const_mul _),
    integral_const_mul,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  change _ - 2*m*m+m^2 ≤ _
  nlinarith only [sq_nonneg m]

end Diffuse
