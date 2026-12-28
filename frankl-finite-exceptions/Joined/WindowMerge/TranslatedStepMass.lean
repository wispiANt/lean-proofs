module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open MeasureTheory Filter
open scoped Topology Interval

namespace WindowMerge

private theorem translated_step_fubini (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hm : Measurable f) (hf : Integrable f volume) :
    Integrable (fun z : ℝ × ℝ => f (z.2-z.1)) (volume.prod μ) ∧
      ∀ x : ℝ, (∫ s : ℝ, f (x-s)) = ∫ s, f s := by
  have hmeasure (x : ℝ) : MeasurePreserving (fun s : ℝ => x-s) volume volume := by
    have hn : MeasurePreserving (fun s : ℝ => -s) volume volume := by
      refine ⟨measurable_neg,?_⟩
      simp
    have he : (fun s : ℝ => x-s) = (x + ·) ∘ (fun s : ℝ => -s) :=
      funext fun s => sub_eq_add_neg x s
    rw [he]
    exact (measurePreserving_add_left (volume : Measure ℝ) x).comp hn
  have hEmb (x : ℝ) : MeasurableEmbedding (fun s : ℝ => x-s) := by
    have he : (fun s : ℝ => x-s) = (Homeomorph.addLeft x) ∘ (Homeomorph.neg ℝ) := by
      funext s
      simp [sub_eq_add_neg]
    rw [he]
    exact (Homeomorph.addLeft x).isClosedEmbedding.measurableEmbedding.comp
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hI (x : ℝ) : ∫ s : ℝ, f (x-s) = ∫ s, f s :=
    (hmeasure x).integral_comp (hEmb x) f
  have hN (x : ℝ) : ∫ s : ℝ, ‖f (x-s)‖ = ∫ s, ‖f s‖ :=
    (hmeasure x).integral_comp (hEmb x) (fun s => ‖f s‖)
  let h (z : ℝ × ℝ) := f (z.2-z.1)
  have hMeas : Measurable h := hm.comp (measurable_snd.sub measurable_fst)
  have hi : Integrable h (volume.prod μ) := by
    refine (integrable_prod_iff' hMeas.aestronglyMeasurable).2 ⟨?_,?_⟩
    · exact Filter.Eventually.of_forall fun x => (hmeasure x).integrable_comp_of_integrable hf
    · have hs : (fun x : ℝ => ∫ s : ℝ, ‖h (s,x)‖) = fun _ => ∫ s : ℝ, ‖f s‖ := funext hN
      rw [hs]
      exact integrable_const _
  exact ⟨hi,hI⟩

/-- The mean of a translated integrable derivative has the same
total mass as the derivative. In particular this applies to a
Gaussian reference law and a smooth step of total change one. -/
theorem translated_step_integrable_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hm : Measurable f) (hf : Integrable f volume) :
    Integrable (fun s : ℝ => ∫ x, f (x-s) ∂μ) volume ∧
      (∫ s : ℝ, ∫ x, f (x-s) ∂μ) = ∫ t, f t := by
  let h (z : ℝ × ℝ) := f (z.2-z.1)
  obtain ⟨hi,hI⟩ := translated_step_fubini μ f hm hf
  refine ⟨hi.integral_prod_left,?_⟩
  calc
    _ = ∫ z, h z ∂volume.prod μ := (integral_prod h hi).symm
    _ = ∫ x, ∫ s : ℝ, h (s,x) ∂volume ∂μ := integral_prod_symm h hi
    _ = _ := by simp [h,hI,integral_const,measureReal_def]

theorem translated_step_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hm : Measurable f) (hf : Integrable f volume) :
    (∫ s : ℝ, ∫ x, f (x-s) ∂μ) = ∫ t, f t :=
  (translated_step_integrable_mass μ f hm hf).2

/-- The two expected derivatives in the independent Gaussian limit
integrate to the product of the two total derivative masses. -/
theorem translated_step_product_limit (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f volume) (hgi : Integrable g volume) :
    Tendsto (fun R : ℝ =>
      (∫ s in -R..R, ∫ x, f (x-s) ∂μ)*(∫ t in -R..R, ∫ y, g (y-t) ∂ν)) atTop
      (𝓝 ((∫ t, f t)*(∫ t, g t))) := by
  obtain ⟨hiμ,hμ⟩ := translated_step_integrable_mass μ f hf hfi
  obtain ⟨hiν,hν⟩ := translated_step_integrable_mass ν g hg hgi
  have hbot : Tendsto (fun R : ℝ => -R) atTop atBot := tendsto_neg_atTop_atBot
  have h₁ := intervalIntegral_tendsto_integral hiμ hbot tendsto_id
  have h₂ := intervalIntegral_tendsto_integral hiν hbot tendsto_id
  rw [hμ] at h₁
  rw [hν] at h₂
  exact h₁.mul h₂


/-- Uniform in the smoothing width. A unit-mass derivative supported
on the unit interval around zero retains the whole mass of every
translate with center in the box shrunk by one. -/
theorem translated_step_mass_sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hm : Measurable f) (hf : Integrable f volume)
    (hn : ∀ x, 0 ≤ f x) (hs : ∀ x, 1 < |x| → f x = 0)
    (hmass : (∫ x, f x) = 1) (R : ℝ) :
    μ.real (Set.Ioc (-(R-1)) (R-1)) ≤
      (∫ s in Set.Ioc (-R) R, ∫ x, f (x-s) ∂μ) ∧
    (∫ s in Set.Ioc (-R) R, ∫ x, f (x-s) ∂μ) ≤ 1 := by
  let h (z : ℝ × ℝ) := f (z.2-z.1)
  obtain ⟨hi,hI⟩ := translated_step_fubini μ f hm hf
  let I := Set.Ioc (-R) R
  let J := Set.Ioc (-(R-1)) (R-1)
  let m := (volume : Measure ℝ).restrict I
  have hi' : Integrable h (m.prod μ) := by
    unfold m
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hi.integrableOn
  constructor
  · have he : (∫ s in I, ∫ x, f (x-s) ∂μ) = ∫ x, (∫ s in I, f (x-s)) ∂μ := by
      exact (integral_prod h hi').symm.trans (integral_prod_symm h hi')
    rw [he]
    have hin (x : ℝ) (hx : x ∈ J) : (∫ s in I, f (x-s)) = 1 := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans ((hI x).trans hmass)
      intro y hy
      apply hs
      by_contra! hxy
      have hz := abs_le.mp hxy
      exact hy ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have him : Integrable (J.indicator (fun _ => (1:ℝ))) μ :=
      (integrable_const _).indicator measurableSet_Ioc
    have hbd : J.indicator (fun _ => (1:ℝ)) ≤ fun x => ∫ s in I, f (x-s) := by
      intro x
      by_cases hx : x ∈ J
      · rw [Set.indicator_of_mem hx]; exact (hin x hx).ge
      · rw [Set.indicator_of_notMem hx]
        exact integral_nonneg fun _ => hn _
    have hle := integral_mono him hi'.integral_prod_right hbd
    rw [integral_indicator (show MeasurableSet J from measurableSet_Ioc), setIntegral_const,
      smul_eq_mul, mul_one] at hle
    exact hle
  · exact (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun s => integral_nonneg fun x => hn (x-s))
      (translated_step_integrable_mass μ f hm hf).1).trans_eq
        ((translated_step_integral μ f hm hf).trans hmass)


private theorem translated_step_inner_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun R : ℝ => μ.real (Set.Ioc (-(R-1)) (R-1))) atTop (𝓝 1) := by
  let J (R : ℝ) := Set.Ioc (-(R-1)) (R-1)
  have hm : Monotone J := by
    intro a b hab
    exact Set.Ioc_subset_Ioc (by linarith) (by linarith)
  have he : (⋃ R, J R) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx := abs_le.mp (le_refl |x|)
    exact Set.mem_iUnion.mpr ⟨|x|+2,by constructor <;> linarith⟩
  have ht := tendsto_setIntegral_of_monotone (fun R => measurableSet_Ioc) hm
    (integrable_const (μ := μ) (1:ℝ)).integrableOn
  rw [he] at ht
  simpa only [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,measure_univ,ENNReal.toReal_one,J] using ht

/-- The width can be chosen after the displacement box. -/
theorem translated_step_box_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ f : ℝ → ℝ, Measurable f → Integrable f volume →
      (∀ x, 0 ≤ f x) → (∀ x, 1 < |x| → f x = 0) → (∫ x, f x) = 1 →
      |(∫ s in Set.Ioc (-R) R, ∫ x, f (x-s) ∂μ)-1| ≤ ε := by
  intro ε hε
  filter_upwards [(translated_step_inner_mass μ).eventually (lt_mem_nhds
    (by linarith : 1-ε < 1))] with R hR
  intro f hm hf hn hs hmass
  obtain ⟨hl,hu⟩ := translated_step_mass_sandwich μ f hm hf hn hs hmass R
  change 1-ε < μ.real (Set.Ioc (-(R-1)) (R-1)) at hR
  rw [abs_le]
  constructor <;> linarith

end WindowMerge
