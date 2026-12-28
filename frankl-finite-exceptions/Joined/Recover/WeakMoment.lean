module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ENNReal

namespace Window.Recover

set_option maxHeartbeats 500000 in
private theorem weak_second_bound (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hT : Tendsto μ atTop (𝓝 ν)) (f : ℝ → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : 0 ≤ C) (hInt : ∀ i, Integrable (fun x => f x^2) (μ i : Measure ℝ))
    (hBound : ∀ i, (∫ x, f x^2 ∂(μ i : Measure ℝ)) ≤ C) :
    Integrable (fun x => f x^2) (ν : Measure ℝ) ∧ (∫ x, f x^2 ∂(ν : Measure ℝ)) ≤ C := by
  let g : ℕ → ℝ≥0∞ := fun i => ∫⁻ x, ENNReal.ofReal (f x^2) ∂(μ i : Measure ℝ)
  have hCont : Continuous (fun x : ℝ => f x^2) := by fun_prop
  have hPop : (∫⁻ x, ENNReal.ofReal (f x^2) ∂(ν : Measure ℝ)) ≤ atTop.liminf g :=
    lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hCont
      (fun x => sq_nonneg (f x)) (fun G hG =>
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT hG)
  have hUpper (i : ℕ) : (∫⁻ x, ENNReal.ofReal (f x^2) ∂(μ i : Measure ℝ)) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt i) (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hBound i)
  have hLim : atTop.limsup g ≤ ENNReal.ofReal C :=
    limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hUpper)
  have hLim' : atTop.liminf g ≤ atTop.limsup g :=
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  have hν₂ := hPop.trans (hLim'.trans hLim)
  have hνI : Integrable (fun x => f x^2) (ν : Measure ℝ) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hCont.aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hν₂
  have hνC : (∫ x, f x^2 ∂(ν : Measure ℝ)) ≤ C := by
    rw [← ofReal_integral_eq_lintegral_ofReal hνI (ae_of_all _ fun _ => sq_nonneg _)] at hν₂
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hν₂
  exact ⟨hνI,hνC⟩

private theorem integrable_of_second (f : ℝ → ℝ) (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x)
    (ρ : ProbabilityMeasure ℝ) (h₂ : Integrable (fun x => f x^2) (ρ : Measure ℝ)) :
    Integrable f (ρ : Measure ℝ) := by
  apply ((integrable_const (1 : ℝ)).add h₂).mono' hf.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    change ‖f x‖ ≤ 1+f x^2
    rw [Real.norm_of_nonneg (h₀ x)]
    nlinarith only [sq_nonneg (f x-1)]

set_option maxHeartbeats 600000 in
/-- A uniform second-moment bound permits integration of a nonnegative
continuous function through weak convergence. -/
theorem weak_moment_limit (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hT : Tendsto μ atTop (𝓝 ν)) (f : ℝ → ℝ) (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x)
    (C : ℝ) (hC : 0 ≤ C) (hInt : ∀ i, Integrable (fun x => f x^2) (μ i : Measure ℝ))
    (hBound : ∀ i, (∫ x, f x^2 ∂(μ i : Measure ℝ)) ≤ C) :
    Integrable f (ν : Measure ℝ) ∧ Tendsto (fun i => ∫ x, f x ∂(μ i : Measure ℝ))
      atTop (𝓝 (∫ x, f x ∂(ν : Measure ℝ))) := by
  obtain ⟨hνI,hνC⟩ := weak_second_bound μ ν hT f hf C hC hInt hBound
  refine ⟨integrable_of_second f hf h₀ ν hνI, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let M := 4*(1+C)/ε
  have hM : 0 < M := by dsimp [M]; positivity
  let g : ℝ →ᵇ ℝ := ⟨⟨fun x => min (f x) M,hf.min continuous_const⟩,
    ⟨2*M,fun x y => by
      change dist (min (f x) M) (min (f y) M) ≤ 2*M
      rw [Real.dist_eq,abs_le]
      have hx : 0 ≤ min (f x) M := le_min (h₀ x) hM.le
      have hy : 0 ≤ min (f y) M := le_min (h₀ y) hM.le
      constructor <;> linarith only [hx,hy,min_le_right (f x) M,min_le_right (f y) M,hM]⟩⟩
  have hErr (ρ : ProbabilityMeasure ℝ) (h₂ : Integrable (fun x => f x^2) (ρ : Measure ℝ))
      (hc : (∫ x, f x^2 ∂(ρ : Measure ℝ)) ≤ C) :
      |(∫ x, f x ∂(ρ : Measure ℝ))-(∫ x, g x ∂(ρ : Measure ℝ))| ≤ C/M := by
    have hg := BoundedContinuousFunction.integrable (ρ : Measure ℝ) g
    rw [← integral_sub (integrable_of_second f hf h₀ ρ h₂) hg,abs_of_nonneg (integral_nonneg fun x => sub_nonneg.mpr (min_le_left _ _))]
    calc
      _ ≤ ∫ x, f x^2/M ∂(ρ : Measure ℝ) := by
        apply integral_mono ((integrable_of_second f hf h₀ ρ h₂).sub hg) (h₂.div_const M)
        intro x
        change f x-min (f x) M ≤ f x^2/M
        by_cases h : f x ≤ M
        · rw [min_eq_left h,sub_self]
          positivity
        · rw [min_eq_right (le_of_not_ge h)]
          apply (le_div_iff₀ hM).mpr
          have hu := mul_le_mul_of_nonneg_left (le_of_not_ge h) (h₀ x)
          nlinarith only [hu,sq_nonneg M]
      _ ≤ C/M := by rw [integral_div]; exact div_le_div_of_nonneg_right hc hM.le
  have hSmall : C/M < ε/4 := by
    apply (div_lt_iff₀ hM).mpr
    have h : (ε/4)*M = 1+C := by dsimp [M]; field_simp [hε.ne'] <;> ring
    rw [h]
    linarith
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hT g
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (by positivity)] with i hi
  rw [Real.dist_eq] at hi ⊢
  have h₁ := hErr (μ i) (hInt i) (hBound i)
  have h₂ := hErr ν hνI hνC
  rw [abs_le] at h₁ h₂
  rw [abs_lt] at hi ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hi.1,hi.2,hSmall]

end Window.Recover
