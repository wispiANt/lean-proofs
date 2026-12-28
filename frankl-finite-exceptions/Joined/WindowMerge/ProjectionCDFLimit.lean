module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace WindowMerge

private theorem Ioc_probability_real (μ : ProbabilityMeasure ℝ) {a b : ℝ} (h : a ≤ b) :
    (μ : Measure ℝ).real (Ioc a b) = (μ : Measure ℝ).real (Iic b) - (μ : Measure ℝ).real (Iic a) := by
  have he : Ioc a b = Iic b \ Iic a := by ext x; simp [and_comm,not_le]
  rw [he,measureReal_sdiff (Iic_subset_Iic.2 h) measurableSet_Iic]

/-- Pointwise convergence of scalar distribution functions gives weak
convergence. The half-open intervals form a neighborhood π-system. -/
theorem probability_tendsto_of_cdf
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (h : ∀ x, Tendsto (fun n => (μ n : Measure ℝ).real (Iic x)) atTop
      (𝓝 ((ν : Measure ℝ).real (Iic x)))) :
    Tendsto μ atTop (𝓝 ν) := by
  let S := {s : Set ℝ | ∃ a b : ℝ, s = Ioc a b}
  have hS : IsPiSystem S := by
    rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩ _
    refine ⟨max a c,min b d,?_⟩
    ext x
    simp only [mem_inter_iff,mem_Ioc,max_lt_iff,le_min_iff]
    tauto
  apply hS.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro s ⟨a,b,rfl⟩
    exact measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨a,b,⟨hax,hxb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hU.mem_nhds hx)
    obtain ⟨c,hxc,hcb⟩ := exists_between hxb
    exact ⟨Ioc a c,⟨a,c,rfl⟩,Ioc_mem_nhds hax hxc,(Ioc_subset_Ioo_right hcb).trans hs⟩
  · rintro s ⟨a,b,rfl⟩
    by_cases hab : a ≤ b
    · have hh := (h b).sub (h a)
      simp only [← Ioc_probability_real _ hab] at hh
      exact NNReal.tendsto_coe.1 (by simpa using hh)
    · simpa [Ioc_eq_empty (not_lt_of_ge (le_of_not_ge hab))] using tendsto_const_nhds

/-- A version of Cramér–Wold for probability laws, which can come
from sampling spaces that vary with the population. -/
theorem probability_tendsto_of_projection_cdfs {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    (μ : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (h : ∀ t : E, ∀ x : ℝ, Tendsto
      (fun k => ((μ k : Measure E).map (fun y => inner ℝ y t)).real (Iic x))
      atTop (𝓝 (((ν : Measure E).map (fun y => inner ℝ y t)).real (Iic x)))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have hm : Measurable (fun y => inner ℝ y t) :=
    (continuous_id.inner continuous_const).measurable
  let μ' (k : ℕ) := (μ k).map (fun y => inner ℝ y t)
  let ν' := ν.map (fun y => inner ℝ y t)
  have h' : Tendsto μ' atTop (𝓝 ν') := probability_tendsto_of_cdf μ' ν' (h t)
  have hc := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 h') (1:ℝ)
  have he (ρ : ProbabilityMeasure E) : charFun (ρ : Measure E) t =
      charFun ((ρ : Measure E).map (fun y => inner ℝ y t)) 1 := by
    have hh := charFun_map_eq_charFun_map_inner_one (μ := (ρ : Measure E))
      (Y := id) aemeasurable_id t
    simpa only [Measure.map_id,id_eq] using hh
  simpa only [μ',ν',ProbabilityMeasure.toMeasure_map,← he] using hc

end WindowMerge
