module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Joined.PriceGaussian
public import Joined.PriceSectionAverage

@[expose] public section

/-! Pointwise supported densities and their scalar observables before
taking random sections. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace Diffuse

theorem price_box_borel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Set Ω) (hA : MeasurableSet A) (H : ℝ) (hH : 0 ≤ H)
    (h : Lp ℝ 2 μ) (hcap : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ H)
    (hSupp : h =ᵐ[μ.restrict Aᶜ] 0) :
    ∃ g : Ω → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ H) ∧
      (∀ x ∉ A, g x = 0) ∧ g =ᵐ[μ] h := by
  let k := (Lp.aestronglyMeasurable h).mk h
  let g := A.indicator (fun x => max 0 (min H (k x)))
  have hk : h =ᵐ[μ] k := (Lp.aestronglyMeasurable h).ae_eq_mk
  have hkm : Measurable k := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
  refine ⟨g,(measurable_const.max (measurable_const.min hkm)).indicator hA,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ A
    · dsimp only [g]
      rw [indicator_of_mem hx]
      exact ⟨le_max_left _ _,max_le hH (min_le_left _ _)⟩
    · simp [g,hx,hH]
  · exact fun x hx => indicator_of_notMem hx _
  · have hz : ∀ᵐ x ∂μ, x ∈ Aᶜ → h x = 0 :=
      (ae_restrict_iff' hA.compl).mp hSupp
    filter_upwards [hk,hcap,hz] with x hx hh hh'
    by_cases hm : x ∈ A
    · dsimp only [g]
      rw [indicator_of_mem hm,← hx,min_eq_right hh.2,max_eq_right hh.1]
    · exact (indicator_of_notMem hm _).trans (hh' hm).symm

variable {T : Type*} [Fintype T] [MeasurableSpace T] [DiscreteMeasurableSpace T]

def priceTypeAverage {N : ℕ} (π : PMF T) (g : T × Vec N → ℝ) (x : Vec N) :=
  ∑ τ, (π τ).toReal*g (τ,x)

theorem price_type_probability_sum (π : PMF T) : ∑ τ, (π τ).toReal = 1 := by
  have hp : (∑ τ, π τ) = 1 := by simpa only [tsum_fintype] using π.tsum_coe
  rw [← ENNReal.toReal_sum (fun τ _ => π.apply_ne_top τ),hp,ENNReal.toReal_one]

theorem priceTypeAverage_measurable {N : ℕ} (π : PMF T) (g : T × Vec N → ℝ)
    (hg : Measurable g) : Measurable (priceTypeAverage π g) := by
  unfold priceTypeAverage
  apply Finset.measurable_sum
  intro τ _
  exact (hg.comp (measurable_const.prodMk measurable_id)).const_mul _

theorem priceTypeAverage_abs_le {N : ℕ} (π : PMF T) (g : T × Vec N → ℝ)
    (B : ℝ) (hB : ∀ p, |g p| ≤ B) (x : Vec N) :
    |priceTypeAverage π g x| ≤ B := by
  unfold priceTypeAverage
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact (sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hB _) ENNReal.toReal_nonneg).trans_eq
    (by rw [← sum_mul,price_type_probability_sum,one_mul])

theorem priceTypeAverage_expectation {N : ℕ} (π : PMF T) (g : T × Vec N → ℝ)
    (hg : Measurable g) (B : ℝ) (hB : ∀ p, |g p| ≤ B) :
    (∫ x, priceTypeAverage π g x ∂stdGaussian (Vec N)) = ∫ p, g p ∂priceMeasure π N := by
  let γ := stdGaussian (Vec N)
  have hi : Integrable g (π.toMeasure.prod γ) :=
    (integrable_const B).mono' hg.aestronglyMeasurable (ae_of_all _ hB)
  rw [priceMeasure,integral_prod _ hi]
  have hfi : Integrable (fun τ => ∫ x, g (τ,x) ∂γ) π.toMeasure := hi.integral_prod_left
  rw [PMF.integral_eq_tsum π _ hfi,tsum_fintype]
  simp only [priceTypeAverage,smul_eq_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    rfl
  · intro τ _
    apply (integrable_const B).const_mul (π τ).toReal |>.mono'
      ((hg.comp (measurable_const.prodMk measurable_id)).const_mul _).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB _) ENNReal.toReal_nonneg

end Diffuse
