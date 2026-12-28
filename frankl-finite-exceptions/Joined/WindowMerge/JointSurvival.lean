module

public import Joined.WindowMerge.ShiftedComparison
public import Joined.WindowMerge.SplitCovarianceResidual

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section

theorem mixture_event {I : Type*} [Fintype I] {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (w : I → ℝ) (ν : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (P : Sigma Ω → Prop) [DecidablePred P] (hp : MeasurableSet {x | P x}) :
    (∑ r, w r*(∫ x, if P ⟨r,x⟩ then (1:ℝ) else 0 ∂ν r)) =
      (finitePathMixture w ν).real {x | P x} := by
  have h := path_mixture_integral w ν hw hw₁ _ (ClipBound.test univ P hp)
  refine h.symm.trans ?_
  rw [← integral_indicator_one hp]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : P x <;> simp [Set.indicator,hx]

theorem joint_survival_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S T : Set Ω) (ht : MeasurableSet T) :
    let p := μ.real S
    let q := μ.real T
    let z := μ.real (S ∩ T)
    |z-q*p| ≤ p*(1-p) ∧ |z-q*p| ≤ q*(1-q) := by
  intro p q z
  rw [mul_comm q p]
  have h (E : Set Ω) : μ.real E ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  refine indicator_covariance_marginal_bounds p q z ⟨measureReal_nonneg,h S⟩
    ⟨measureReal_nonneg,h T⟩ measureReal_nonneg ?_ (measureReal_mono inter_subset_left)
    (measureReal_mono inter_subset_right)
  unfold p q z
  linarith only [measureReal_union_add_inter (μ := μ) (s := S) ht,h (S ∪ T)]

theorem centered_tail_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (m t : ℝ) :
    measuredCutoffTail μ (fun x => X x-m) t = measuredCutoffTail μ X (t+m) := by
  simp only [measuredCutoffTail,le_sub_iff_add_le]

theorem spread_pos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (s : ℝ) :
    0 ≤ measuredCutoffTail μ X s*(1-measuredCutoffTail μ X s) :=
  mul_nonneg measureReal_nonneg (sub_nonneg.mpr
    ((measureReal_mono (subset_univ _)).trans_eq probReal_univ))
end
end WindowMerge
