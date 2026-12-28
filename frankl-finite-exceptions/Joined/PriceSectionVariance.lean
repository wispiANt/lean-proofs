module

public import Joined.PriceNoiseSection
public import Joined.PriceSphereInner

@[expose] public section

/-! The mass and score variances of the Gaussian random section. -/

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace Diffuse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def priceSectionValue {n : ℕ} (x : Vec n) (g : Fin n → E) : E :=
  ∑ i, x i • g i

theorem priceSection_measurable {n : ℕ} :
    Measurable (fun p : (Fin n → E) × Vec n => priceSectionValue p.2 p.1) := by
  unfold priceSectionValue
  apply Finset.measurable_sum
  intro i _
  have hg : Measurable (fun p : (Fin n → E) × Vec n => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hx : Measurable (fun p : (Fin n → E) × Vec n => p.2 i) := by fun_prop
  exact hx.smul hg

theorem priceSection_pair {n : ℕ} (x y : Vec n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    PriceNoise.IsPair (Measure.pi (fun _ : Fin n => stdGaussian E))
      (priceSectionValue x) (priceSectionValue y) ⟪x,y⟫ := by
  have h₁ : ∑ i : Fin n, (x i)^2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq,hx,one_pow]
  have h₂ : ∑ i : Fin n, (y i)^2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq,hy,one_pow]
  have hi : ⟪x,y⟫ = ∑ i : Fin n, x i*y i := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
  rw [hi]
  exact PriceNoise.isPair_section x.ofLp y.ofLp h₁ h₂

set_option maxHeartbeats 1000000 in
/-- The scalar random-section average of a centered bounded function
has dimension-uniform variance tending to zero. -/
theorem price_section_scalar_variance {n : ℕ} (hn : 0 < n) (φ : E → ℝ) (hm : Measurable φ)
    (H : ℝ) (hH : 0 ≤ H) (hbound : ∀ x, |φ x| ≤ H)
    (hz : ∫ x, φ x ∂stdGaussian E = 0) :
    (∫ g : Fin n → E, (∫ x, φ (priceSectionValue x g) ∂priceSphereLaw n)^2
      ∂Measure.pi (fun _ : Fin n => stdGaussian E)) ≤
      (∫ x, φ x^2 ∂stdGaussian E) * Real.sqrt (1/n) := by
  let σ := priceSphereLaw n
  let μ := Measure.pi (fun _ : Fin n => stdGaussian E)
  let F (g : Fin n → E) (x : Vec n) := φ (priceSectionValue x g)
  let N := ∫ x, φ x^2 ∂(stdGaussian E)
  have hN : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  have hlp : MemLp φ 2 (stdGaussian E) := (memLp_top_of_bound hm.aestronglyMeasurable H
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbound x)).mono_exponent le_top
  let A (p : (Fin n → E) × (Vec n × Vec n)) := F p.1 p.2.1 * F p.1 p.2.2
  have hA : Measurable A := by
    have hA₁ : Measurable (fun p : (Fin n → E) × (Vec n × Vec n) => (p.1,p.2.1)) := by fun_prop
    have hA₂ : Measurable (fun p : (Fin n → E) × (Vec n × Vec n) => (p.1,p.2.2)) := by fun_prop
    exact (hm.comp (priceSection_measurable.comp hA₁)).mul (hm.comp (priceSection_measurable.comp hA₂))
  have hboundA (p : (Fin n → E) × (Vec n × Vec n)) : ‖A p‖ ≤ H^2 := by
    unfold A
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,pow_two]
    exact mul_le_mul (hbound _) (hbound _) (abs_nonneg _) hH
  have hI : Integrable A (μ.prod (σ.prod σ)) :=
    (memLp_top_of_bound hA.aestronglyMeasurable (H^2) (ae_of_all _ hboundA)).integrable le_top
  have he (g : Fin n → E) : (∫ x, F g x ∂σ)^2 = ∫ xy, A (g,xy) ∂σ.prod σ := by
    change _ = ∫ xy : Vec n × Vec n, F g xy.1*F g xy.2 ∂σ.prod σ
    rw [integral_prod_mul,pow_two]
  change (∫ g, (∫ x, F g x ∂σ)^2 ∂μ) ≤ N*_
  simp_rw [he]
  rw [← integral_prod A hI,integral_prod_symm A hI]
  have hInt : Integrable (fun xy : Vec n × Vec n => N*|⟪xy.1,xy.2⟫|) (σ.prod σ) := by
    refine (memLp_top_of_bound (by fun_prop) N ?_).integrable le_top
    have hunit : ∀ᵐ xy : Vec n × Vec n ∂σ.prod σ, ‖xy.1‖ = 1 ∧ ‖xy.2‖ = 1 :=
      (Measure.ae_prod_iff_ae_ae (by
        exact (measurableSet_eq_fun (continuous_norm.measurable.comp measurable_fst) measurable_const).inter
          (measurableSet_eq_fun (continuous_norm.measurable.comp measurable_snd) measurable_const))).mpr (by
        filter_upwards [priceSphereLaw_ae_unit hn] with x hx
        filter_upwards [priceSphereLaw_ae_unit hn] with y hy
        exact ⟨hx,hy⟩)
    filter_upwards [hunit] with xy hh
    have h := abs_real_inner_le_norm xy.1 xy.2
    rw [hh.1,hh.2,mul_one] at h
    rw [Real.norm_of_nonneg (mul_nonneg hN (abs_nonneg _))]
    exact mul_le_of_le_one_right hN h
  have hmono : (∫ xy : Vec n × Vec n, (∫ g, A (g,xy) ∂μ) ∂σ.prod σ) ≤
      ∫ xy : Vec n × Vec n, N*|⟪xy.1,xy.2⟫| ∂σ.prod σ := by
    apply integral_mono_ae hI.swap.integral_prod_left hInt
    have hm' : Measurable (fun xy : Vec n × Vec n => ∫ g, A (g,xy) ∂μ) :=
      hA.stronglyMeasurable.integral_prod_left'.measurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm' (by fun_prop))).mpr
    filter_upwards [priceSphereLaw_ae_unit hn] with x hx
    filter_upwards [priceSphereLaw_ae_unit hn] with y hy
    have hp := priceSection_pair (E := E) x y hx hy
    have hcorr : ⟪x,y⟫^2 ≤ 1 := by
      have hh := abs_real_inner_le_norm x y
      rw [hx,hy,mul_one] at hh
      nlinarith [sq_abs ⟪x,y⟫,abs_nonneg ⟪x,y⟫]
    exact (le_abs_self _).trans ((PriceNoise.pair_one hm hlp hz hcorr hp).trans_eq (mul_comm _ _))
  refine hmono.trans ?_
  rw [integral_prod _ hInt]
  have hfint : Integrable (fun x : Vec n => ∫ y, N*|⟪x,y⟫| ∂σ) σ := hInt.integral_prod_left
  refine (integral_mono_ae hfint (integrable_const (N*Real.sqrt (1/n))) ?_).trans_eq (by simp)
  filter_upwards [priceSphereLaw_ae_unit hn] with x hx
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (priceSphereLaw_inner_abs_moments hn x hx).1 hN

end Diffuse
