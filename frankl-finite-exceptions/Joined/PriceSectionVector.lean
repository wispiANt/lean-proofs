module

public import Joined.PriceSectionVariance

@[expose] public section

/-! The squared norm of the first section moment has an additional
small factor from the sphere inner product. -/

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace Diffuse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1000000 in
/-- The first moment of a bounded random section has a dimension-uniform
second moment of order strictly smaller than the reciprocal sphere dimension. -/
theorem price_section_vector_variance {n : ℕ} (hn : 0 < n) (φ : E → ℝ) (hm : Measurable φ)
    (H : ℝ) (hH : 0 ≤ H) (hbound : ∀ x, |φ x| ≤ H)
    (hz : ∫ x, φ x ∂stdGaussian E = 0)
    (hl : ∀ v : E, ∫ x, φ x * ⟪v,x⟫ ∂stdGaussian E = 0) :
    (∫ g : Fin n → E, ‖∫ x, φ (priceSectionValue x g) • x ∂priceSphereLaw n‖^2
      ∂Measure.pi (fun _ : Fin n => stdGaussian E)) ≤
      (∫ x, φ x^2 ∂stdGaussian E) * Real.sqrt ((1/n)*(3/(n*(n+2)))) := by
  let σ := priceSphereLaw n
  let μ := Measure.pi (fun _ : Fin n => stdGaussian E)
  let F (g : Fin n → E) (x : Vec n) := φ (priceSectionValue x g)
  let N := ∫ x, φ x^2 ∂(stdGaussian E)
  have hN : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  have hlp : MemLp φ 2 (stdGaussian E) := (memLp_top_of_bound hm.aestronglyMeasurable H
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbound x)).mono_exponent le_top
  let U (g : Fin n → E) (x : Vec n) : Vec n := F g x • x
  let A (p : (Fin n → E) × (Vec n × Vec n)) :=
    ⟪p.2.1,p.2.2⟫ * (F p.1 p.2.1 * F p.1 p.2.2)
  have hA : Measurable A := by
    have hA₁ : Measurable (fun p : (Fin n → E) × (Vec n × Vec n) => (p.1,p.2.1)) := by fun_prop
    have hA₂ : Measurable (fun p : (Fin n → E) × (Vec n × Vec n) => (p.1,p.2.2)) := by fun_prop
    exact (by fun_prop : Measurable (fun p : (Fin n → E) × (Vec n × Vec n) => ⟪p.2.1,p.2.2⟫)).mul
      ((hm.comp (priceSection_measurable.comp hA₁)).mul (hm.comp (priceSection_measurable.comp hA₂)))
  have hunit : ∀ᵐ xy : Vec n × Vec n ∂σ.prod σ, ‖xy.1‖ = 1 ∧ ‖xy.2‖ = 1 :=
    (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun (continuous_norm.measurable.comp measurable_fst) measurable_const).inter
        (measurableSet_eq_fun (continuous_norm.measurable.comp measurable_snd) measurable_const))).mpr (by
      filter_upwards [priceSphereLaw_ae_unit hn] with x hx
      filter_upwards [priceSphereLaw_ae_unit hn] with y hy
      exact ⟨hx,hy⟩)
  have hI : Integrable A (μ.prod (σ.prod σ)) := by
    refine (memLp_top_of_bound hA.aestronglyMeasurable (H^2) ?_).integrable le_top
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)).ae hunit] with p hp
    have hi := abs_real_inner_le_norm p.2.1 p.2.2
    rw [hp.1,hp.2,mul_one] at hi
    unfold A
    simp only [norm_mul,Real.norm_eq_abs]
    exact (mul_le_mul hi (mul_le_mul (hbound _) (hbound _) (abs_nonneg _) hH)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one).trans_eq (by ring)
  have hU (g : Fin n → E) : Integrable (U g) σ := by
    have hm' : Measurable (U g) := (hm.comp (priceSection_measurable.comp
      (measurable_const.prodMk measurable_id))).smul measurable_id
    refine (memLp_top_of_bound hm'.aestronglyMeasurable H ?_).integrable le_top
    filter_upwards [priceSphereLaw_ae_unit hn] with x hx
    rw [show U g x = F g x • x from rfl,norm_smul,hx,mul_one,Real.norm_eq_abs]
    exact hbound _
  have he (g : Fin n → E) : ‖∫ x, U g x ∂σ‖^2 = ∫ xy, A (g,xy) ∂σ.prod σ := by
    have hae : (fun xy : Vec n × Vec n => A (g,xy)) = fun xy => ⟪U g xy.1,U g xy.2⟫ := by
      funext xy
      simp only [A,U,real_inner_smul_left,real_inner_smul_right]
      ring
    rw [hae,integral_prod,← real_inner_self_eq_norm_sq,← integral_inner (hU g)]
    · apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change ⟪∫ x, U g x ∂σ,U g x⟫ = ∫ y, ⟪U g x,U g y⟫ ∂σ
        rw [real_inner_comm,← integral_inner (hU g)]
    · have hm' : Measurable (U g) := (hm.comp (priceSection_measurable.comp
        (measurable_const.prodMk measurable_id))).smul measurable_id
      have hh : Measurable (fun xy : Vec n × Vec n => ⟪U g xy.1,U g xy.2⟫) :=
        continuous_inner.measurable.comp
          ((hm'.comp measurable_fst).prodMk (hm'.comp measurable_snd))
      apply Integrable.mono' ((hU g).norm.mul_prod (hU g).norm) hh.aestronglyMeasurable
      exact ae_of_all _ fun xy => abs_real_inner_le_norm _ _
  change (∫ g, ‖∫ x, U g x ∂σ‖^2 ∂μ) ≤ N*_
  simp_rw [he]
  rw [← integral_prod A hI,integral_prod_symm A hI]
  have hInt : Integrable (fun xy : Vec n × Vec n => N*|⟪xy.1,xy.2⟫|^3) (σ.prod σ) := by
    refine (memLp_top_of_bound (by fun_prop) N ?_).integrable le_top
    filter_upwards [hunit] with xy hh
    have h := abs_real_inner_le_norm xy.1 xy.2
    rw [hh.1,hh.2,mul_one] at h
    rw [Real.norm_of_nonneg (mul_nonneg hN (pow_nonneg (abs_nonneg _) _))]
    exact mul_le_of_le_one_right hN (pow_le_one₀ (abs_nonneg _) h)
  have hmono : (∫ xy : Vec n × Vec n, (∫ g, A (g,xy) ∂μ) ∂σ.prod σ) ≤
      ∫ xy : Vec n × Vec n, N*|⟪xy.1,xy.2⟫|^3 ∂σ.prod σ := by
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
    simp only [A,integral_const_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have h := PriceNoise.pair_two hm hlp hz hl hcorr hp
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
    rw [← sq_abs ⟪x,y⟫]
    ring
  refine hmono.trans ?_
  rw [integral_prod _ hInt]
  have hfint : Integrable (fun x : Vec n => ∫ y, N*|⟪x,y⟫|^3 ∂σ) σ := hInt.integral_prod_left
  refine (integral_mono_ae hfint (integrable_const (N*Real.sqrt ((1/n)*(3/(n*(n+2)))))) ?_).trans_eq (by simp)
  filter_upwards [priceSphereLaw_ae_unit hn] with x hx
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (priceSphereLaw_inner_abs_moments hn x hx).2 hN

end Diffuse
