module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal Topology
namespace WindowMerge

theorem gaussian_interval_mass (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    (gaussianReal m v).real (Icc (-ε) ε) ≤ 2*(Real.sqrt (2*Real.pi*v))⁻¹*ε := by
  let c := (Real.sqrt (2*Real.pi*v))⁻¹
  have h (x) : gaussianPDFReal m v x ≤ c := by
    unfold gaussianPDFReal
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by
        exact neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have he := integral_mono (μ := volume.restrict (Icc (-ε) ε))
    (integrable_gaussianPDFReal m v).restrict (integrable_const c) h
  rw [measureReal_def,gaussianReal_apply_eq_integral _ hv,ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine he.trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
  rw [max_eq_left (show 0 ≤ ε - -ε by linarith)]
  unfold c
  ring

theorem gaussian_interval_eventually {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (X : ∀ n, Ω n → ℝ)
    (hX : ∀ n, Measurable (X n))
    (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hl : Tendsto (fun n => (μ n).map (X n)) atTop
      (𝓝 (⟨gaussianReal m v,inferInstance⟩ : ProbabilityMeasure ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (μ n : Measure (Ω n)).real (X n ⁻¹' Icc (-ε) ε) ≤
      (2*(Real.sqrt (2*Real.pi*v))⁻¹+1)*ε := by
  haveI : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have hb : gaussianReal m v (frontier (Icc (-ε) ε)) = 0 := by
    rw [frontier_Icc (by linarith : -ε ≤ ε)]
    exact ((Set.finite_singleton ε).insert (-ε)).measure_zero _
  have he := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hl
    (E := Icc (-ε) ε) hb
  have hr := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal m v) (Icc (-ε) ε))).comp he
  have hh : (gaussianReal m v (Icc (-ε) ε)).toReal < (2*(Real.sqrt (2*Real.pi*v))⁻¹+1)*ε :=
    (gaussian_interval_mass m v hv ε hε).trans_lt (by linarith)
  filter_upwards [hr.eventually (gt_mem_nhds hh)] with n hn
  rw [← map_measureReal_apply (hX n) measurableSet_Icc]
  exact le_of_lt hn

open scoped NNReal Topology in
open Filter ProbabilityTheory in
theorem gaussian_smoothing_error {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (X F : ∀ n, Ω n → ℝ)
    (hX : ∀ n, Measurable (X n)) (hF : ∀ n x, F n x = 0 ∨ F n x = 1)
    (ha : Tendsto (fun n => (μ n : Measure (Ω n)).real
      {x | F n x ≠ if 0 ≤ X n x then 1 else 0}) atTop (𝓝 0))
    (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hl : Tendsto (fun n => (μ n).map (X n)) atTop
      (𝓝 (⟨gaussianReal m v,inferInstance⟩ : ProbabilityMeasure ℝ)))
    (ε : ℝ) (hε : 0 < ε) (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg₀ : ∀ x, x ≤ -ε → g x = 0) (hg₁ : ∀ x, ε ≤ x → g x = 1)
    :
    ∀ᶠ n in atTop, (∫ x, (F n x-g (X n x))^2 ∂(μ n : Measure (Ω n))) ≤
      (2*(Real.sqrt (2*Real.pi*v))⁻¹+2)*ε := by
  filter_upwards [gaussian_interval_eventually μ X hX m v hv hl ε hε,
    ha.eventually (gt_mem_nhds hε)] with n hn he
  let P : Measure (Ω n) := μ n
  let A := {x | F n x ≠ if 0 ≤ X n x then 1 else 0}
  let B := X n ⁻¹' Icc (-ε) ε
  let S := toMeasurable P (A ∪ B)
  have hs : MeasurableSet S := measurableSet_toMeasurable P _
  have h (x) : (F n x-g (X n x))^2 ≤ S.indicator (1 : Ω n → ℝ) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,Pi.one_apply]
      obtain ⟨hu,hw⟩ := hg (X n x)
      rcases hF n x with e | e <;> rw [e] <;> nlinarith
    have hnot : x ∉ A ∪ B := fun h => hx (subset_toMeasurable P _ h)
    have heq : F n x = if 0 ≤ X n x then 1 else 0 := by
      by_contra h; exact hnot (Or.inl h)
    have ho : X n x ∉ Icc (-ε) ε := fun h => hnot (Or.inr h)
    rw [indicator_of_notMem hx,heq]
    split_ifs with hz
    · rw [hg₁ _ (by by_contra! h; exact ho ⟨by linarith,h.le⟩)]; norm_num
    · rw [hg₀ _ (by by_contra! h; exact ho ⟨h.le,by linarith⟩)]; norm_num
  have hi : Integrable (S.indicator (1 : Ω n → ℝ)) P := (integrable_const (1:ℝ)).indicator hs
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi
    (Eventually.of_forall h)).trans ?_
  rw [integral_indicator_one hs,measureReal_def,measure_toMeasurable]
  refine (measureReal_union_le (μ := P) A B).trans ?_
  change P.real A < ε at he
  change P.real B ≤ _ at hn
  linarith
end WindowMerge
