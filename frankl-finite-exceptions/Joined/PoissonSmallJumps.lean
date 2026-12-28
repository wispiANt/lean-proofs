module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Joined.PoissonShellDecomposition

@[expose] public section

/-! The squared-jump mass omitted by a shrinking cutoff. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section

namespace Diffuse

def poissonSmallJumpSet (n : ℕ) : Set ℝ :=
  {w | |w| < ((n:ℝ)+1)⁻¹} ∩ ({0} : Set ℝ)ᶜ

theorem poisson_smallJumpSet_measurable (n : ℕ) : MeasurableSet (poissonSmallJumpSet n) :=
  (measurableSet_lt continuous_abs.measurable measurable_const).inter
    (measurableSet_singleton _).compl

theorem poisson_smallJumpSet_tendsto (κ : Measure ℝ) [IsFiniteMeasure κ] :
    Tendsto (fun n => κ.real (poissonSmallJumpSet n)) atTop (𝓝 0) := by
  let e (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hpos (n : ℕ) : 0 < e n := by unfold e; positivity
  have he : Tendsto e atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp h
  have hempty : (⋂ n, poissonSmallJumpSet n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hh := Set.mem_iInter.mp hw
    have h0 : |w| ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds he
      (fun n => (hh n).1.le)
    exact (hh 0).2 (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
  have hanti : Antitone poissonSmallJumpSet := by
    intro n m hnm w hw
    refine ⟨show |w| < e n from (show |w| < e m from hw.1).trans_le ?_,hw.2⟩
    apply inv_anti₀ (by positivity)
    have h : (n:ℝ) ≤ m := by exact_mod_cast hnm
    linarith only [h]
  have h := tendsto_measure_iInter_atTop (μ := κ)
    (fun n => (poisson_smallJumpSet_measurable n).nullMeasurableSet)
    hanti ⟨0,measure_ne_top _ _⟩
  rw [hempty,measure_empty] at h
  have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  change Tendsto (fun n => (κ (poissonSmallJumpSet n)).toReal) atTop (𝓝 ((0:ℝ≥0∞).toReal)) at ht
  simpa only [ENNReal.toReal_zero,measureReal_def] using ht

theorem poisson_shell_nonzero_mass (κ : Measure ℝ) [IsFiniteMeasure κ] (n : ℕ) :
    κ.real {0} + κ.real (poissonMarkShell (((n:ℝ)+1)⁻¹)) +
      κ.real (poissonSmallJumpSet n) = κ.real univ := by
  let S := poissonMarkShell (((n:ℝ)+1)⁻¹)
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have h0 : 0 ∉ S := by
    change ¬ ((n:ℝ)+1)⁻¹ ≤ |(0:ℝ)|
    rw [abs_zero]
    exact not_le_of_gt (by positivity)
  have he : S ∪ poissonSmallJumpSet n = ({0} : Set ℝ)ᶜ := by
    ext w
    change (((n:ℝ)+1)⁻¹ ≤ |w| ∨ |w| < ((n:ℝ)+1)⁻¹ ∧ w ≠ 0) ↔ w ≠ 0
    constructor
    · rintro (h|h)
      · rintro rfl
        exact h0 h
      · exact h.2
    · intro hw
      exact (le_or_gt (((n:ℝ)+1)⁻¹) |w|).imp_right (fun h => ⟨h,hw⟩)
  let e := ((n:ℝ)+1)⁻¹
  have hd : Disjoint S (poissonSmallJumpSet n) := by
    refine Set.disjoint_left.mpr ?_
    intro w h₁ h₂
    exact not_lt_of_ge (show e ≤ |w| from h₁) (show |w| < e from h₂.1)
  have h₁ := measureReal_union (μ := κ) hd (poisson_smallJumpSet_measurable n)
  rw [he] at h₁
  have hz : Disjoint ({0} : Set ℝ) ({0} : Set ℝ)ᶜ := disjoint_compl_right
  have h₂ := measureReal_union (μ := κ) hz
    (measurableSet_singleton (0:ℝ)).compl
  rw [Set.union_compl_self] at h₂
  linarith only [h₁,h₂]

end Diffuse
