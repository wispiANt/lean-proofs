module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Joined.WindowMerge.ClipBounds
public import Joined.WindowMerge.FiniteMeasureMixture
public import Joined.WindowMerge.MeasuredSplitMean

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section
variable {I : Type*} [Fintype I] {Ω : I → Type*} [∀ r, MeasurableSpace (Ω r)]

theorem path_mixture_integral (w : I → ℝ) (ν : ∀ r, Measure (Ω r))
    [∀ r, IsProbabilityMeasure (ν r)] (hw : ∀ r, 0 ≤ w r) (hw₁ : ∑ r, w r = 1)
    (F : Sigma Ω → ℝ) (hf : ClipBound univ F) :
    (∫ z, F z ∂finitePathMixture w ν) = ∑ r, w r*(∫ x, F ⟨r,x⟩ ∂ν r) := by
  haveI := finite_path_mixture_prob w ν hw hw₁
  have hi := hf.all_integrable (finitePathMixture w ν)
  unfold finitePathMixture at hi ⊢
  rw [integral_sum_measure hi,tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [scaleContinuousMarks,integral_smul_measure,ENNReal.toReal_ofReal (hw r),
    integral_map (measurable_sigma_mk_path r).aemeasurable hf.1.aestronglyMeasurable,smul_eq_mul]

theorem path_mixture_tail (w : I → ℝ) (ν : ∀ r, Measure (Ω r))
    [∀ r, IsProbabilityMeasure (ν r)] (hw : ∀ r, 0 ≤ w r) (hw₁ : ∑ r, w r = 1)
    (F : Sigma Ω → ℝ) (hf : Measurable F) (s : ℝ) :
    measuredCutoffTail (finitePathMixture w ν) F s =
      ∑ r, w r*(∫ x, if s ≤ F ⟨r,x⟩ then (1:ℝ) else 0 ∂ν r) := by
  have hm : MeasurableSet {x | s ≤ F x} := measurableSet_le measurable_const hf
  have h := path_mixture_integral w ν hw hw₁ _
    (ClipBound.test univ (fun z => s ≤ F z) hm)
  refine Eq.trans ?_ h
  rw [measuredCutoffTail,← integral_indicator_one hm]
  simp only [Set.indicator,Set.mem_setOf_eq,Pi.one_apply]

theorem path_mixture_product (w : I → ℝ) (ν : ∀ r, Measure (Ω r))
    [∀ r, IsProbabilityMeasure (ν r)] (hw : ∀ r, 0 ≤ w r) (hw₁ : ∑ r, w r = 1)
    (F : Sigma Ω × Sigma Ω → ℝ) (hf : ClipBound univ F) :
    let μ := finitePathMixture w ν
    (∫ z, F z ∂μ.prod μ) =
      ∑ r, w r*∑ j, w j*(∫ z, F (⟨r,z.1⟩,⟨j,z.2⟩) ∂(ν r).prod (ν j)) := by
  intro μ
  haveI : IsProbabilityMeasure μ := finite_path_mixture_prob w ν hw hw₁
  have h (r j : I) : ClipBound univ (fun z : Ω r × Ω j => F (⟨r,z.1⟩,⟨j,z.2⟩)) :=
    hf.comp _ (((measurable_sigma_mk_path r).comp measurable_fst).prodMk
      ((measurable_sigma_mk_path j).comp measurable_snd)) (fun _ _ => mem_univ _)
  have hg : ClipBound univ (fun x => ∫ y, F (x,y) ∂μ) := by
    apply ClipBound.average univ univ μ (Filter.Eventually.of_forall fun _ => mem_univ _)
    simpa using hf
  rw [integral_prod _ (hf.all_integrable _),path_mixture_integral w ν hw hw₁ _ hg]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  have hh (x : Ω r) : ClipBound univ (fun y => F (⟨r,x⟩,y)) :=
    hf.comp _ (measurable_const.prodMk measurable_id) (fun _ _ => mem_univ _)
  have he (x : Ω r) := path_mixture_integral w ν hw hw₁ _ (hh x)
  unfold μ
  simp_rw [he]
  have hi (j) := (h r j).all_integrable ((ν r).prod (ν j))
  rw [integral_finsetSum _ (fun j _ => (hi j).integral_prod_left.const_mul (w j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,integral_prod _ (hi j)]
end
end WindowMerge
