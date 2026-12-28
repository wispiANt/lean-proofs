module

public import Joined.Recover.SectionTranslation
public import Joined.Recover.SectionTypeLawBridge

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Diffuse
open scoped ENNReal Topology

namespace Window.Recover

theorem section_shifted_subset {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (τ : EndType (σ.B i)) : σ.shiftedCarrier₀ i τ ⊆ σ.carrier i τ := by
  intro g hg
  exact ⟨g+σ.translation i,hg,0,by simp [SectionSpec.edgeBall],by simp⟩

theorem section_shift_mass {s : Sequence} (hs : s.Base) (σ : SectionSpec s) (i : ℕ) :
    |σ.mass i (σ.shiftedCarrier₀ i) - σ.mass i (σ.carrier₀ i)| ≤
      Real.sqrt (Real.exp (‖σ.translation i‖^2)-1) := by
  classical
  let π := endTypeLaw (s.params i) (σ.B i)
  letI := isProbabilityMeasure_endTypeLaw (s.params i) (hs.1 i).1 (σ.B i)
  let γ := stdGaussian (Vec (σ.middle i))
  let δ := Real.sqrt (Real.exp (‖σ.translation i‖^2)-1)
  have hAtom (τ : EndType (σ.B i)) :
      |γ.real (σ.shiftedCarrier₀ i τ) - γ.real (σ.carrier₀ i τ)| ≤ δ := by
    have hm := (section_carrier₀_closed σ i τ).measurableSet
    have h := stdGaussian_translate_mass_diff_le (σ.translation i) (σ.carrier₀ i τ) hm
    rwa [map_measureReal_apply (by fun_prop) hm] at h
  have hSum : ∑ τ : EndType (σ.B i), π.real {τ} = 1 := by
    rw [MeasureTheory.sum_measureReal_singleton]
    simp
  unfold SectionSpec.mass
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
  refine (sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hAtom τ) measureReal_nonneg).trans_eq ?_
  rw [← sum_mul, hSum, one_mul]

end Window.Recover
