module
public import Critical.PrefixLaw
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

variable {L : ℝ}

structure Coupling (p : Fin r → ℝ) (t : ℕ) (P : Data r) (L : ℝ) (ν : Measure (Joint r)) : Prop where
  prob : IsProbabilityMeasure ν
  marg : ∀ i, ν.map (fun x => x i) = marginal p P L i
  covers : ∀ᵐ x ∂ν, Covers t x

theorem coupling (h : Positive p t P L) : ∃ ν, Coupling p t P L ν := by
  choose μ b a using prefix_law h
  obtain ⟨ν,_,f,m,z⟩ := isCompact_univ.tendsto_subseq (x := μ) (fun _ => Set.mem_univ _)
  refine ⟨ν,inferInstance,fun i => ?_,?_⟩
  · have pr := h.prob i
    apply pref_ext
    intro d g
    let F : C(Joint r,ℝ) := ⟨fun x => g (pref d (x i)),(continuous_pref g).comp (continuous_apply _)⟩
    rw [integral_map (measurable_pi_apply i).aemeasurable (continuous_pref g).aestronglyMeasurable]
    apply tendsto_nhds_unique (((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto ν).comp z)
    apply tendsto_const_nhds.congr'
    have w (k) (l : d ≤ k) : (∫ x, g (pref d x) ∂marginal p P L i) =
        ∫ x, F x ∂(μ k : Measure (Joint r)) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
      simpa only [pref_front,F,ContinuousMap.coe_mk] using (a (d+j) i (fun A => g (front j A))).symm
    exact (m.tendsto_atTop.eventually (eventually_ge_atTop d)).mono fun n y => w _ y
  apply ae_all_iff.mpr
  intro d
  have e : frontier (GoodHead r t d)ᶜ = ∅ := (head_clopen r t d).compl.frontier_eq
  have w := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' z
    (E := (GoodHead r t d)ᶜ) (by rw [e,measure_empty])
  rw [ae_iff]
  apply tendsto_nhds_unique w
  apply tendsto_const_nhds.congr'
  filter_upwards [m.tendsto_atTop.eventually (eventually_ge_atTop d)] with j y
  exact (measure_mono_null (Set.compl_subset_compl.mpr (head_mono y)) (b (f j))).symm
end Critical.Contact
