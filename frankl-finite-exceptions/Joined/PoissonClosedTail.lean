module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Joined.PoissonWeakLaw

@[expose] public section

/-! The maximizing-sequence bounds in §5.1, Step 1. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Diffuse

/-- A closed one-sided event admits moving thresholds in the
Portmanteau inequality. -/
theorem poisson_moving_tail_limsup {ι : Type*} {F : Filter ι} [NeBot F]
    (μ : ι → ProbabilityMeasure ℝ) (μ₀ : ProbabilityMeasure ℝ)
    (a : ι → ℝ) (a₀ : ℝ) (hμ : Tendsto μ F (𝓝 μ₀)) (ha : Tendsto a F (𝓝 a₀)) :
    (F.limsup fun i => (μ i : Measure ℝ) (Iic (a i))) ≤ (μ₀ : Measure ℝ) (Iic a₀) := by
  let Q := {q : ℚ // a₀ < (q : ℝ)}
  let K (q : Q) := Iic (q.1 : ℝ)
  have hd : Directed (· ⊇ ·) K := by
    intro i j
    rcases le_total i.1 j.1 with h|h
    · exact ⟨i,subset_rfl,Iic_subset_Iic.mpr (by exact_mod_cast h)⟩
    · exact ⟨j,Iic_subset_Iic.mpr (by exact_mod_cast h),subset_rfl⟩
  have hK : (⋂ q, K q) = Iic a₀ := by
    ext x
    simp only [K,mem_iInter,mem_Iic]
    constructor
    · intro hx
      by_contra! hn
      obtain ⟨q,hq,hqx⟩ := exists_rat_btwn hn
      exact not_le_of_gt hqx (hx ⟨q,hq⟩)
    · exact fun hx q => hx.trans q.2.le
  obtain ⟨q,hq,_⟩ := exists_rat_btwn (show a₀ < a₀+1 by linarith)
  have hf : ∃ i : Q, (μ₀ : Measure ℝ) (K i) ≠ ∞ := ⟨⟨q,hq⟩,measure_ne_top _ _⟩
  rw [← hK,hd.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet) hf]
  refine le_iInf fun q => ?_
  have hle : ∀ᶠ i in F, (μ i : Measure ℝ) (Iic (a i)) ≤ (μ i : Measure ℝ) (K q) := by
    filter_upwards [ha.eventually (gt_mem_nhds q.2)] with i hi
    exact measure_mono (Iic_subset_Iic.mpr hi.le)
  exact (limsup_le_limsup hle).trans (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ isClosed_Iic)

/-- Finite second moment controls the probability of a lower tail,
in the form needed to exclude unbounded thresholds. -/
theorem poisson_jump_small_tail (κ μ : Measure ℝ) [IsFiniteMeasure κ] [IsProbabilityMeasure μ]
    (hκ : κ (Icc (-1 : ℝ) 1)ᶜ = 0) (hμ : IsJumpLaw κ μ) (d : ℝ) (hd : 0 < d) :
    μ.real (Iic (-d)) ≤ κ.real univ/d^2 := by
  have hsecond := (poisson_jump_mean_second κ μ hκ hμ).2
  have hi : Integrable (fun z : ℝ => z^2) μ := by
    exact integrable_pow_of_integrable_exp_mul (X := id) (by norm_num : (1 : ℝ) ≠ 0)
      (hμ 1).1 (hμ (-1)).1 2
  have hle : d^2 * μ.real (Iic (-d)) ≤ ∫ z : ℝ, z^2 ∂μ := by
    have h₁ := setIntegral_ge_of_const_le_real (c := d^2) (s := Iic (-d)) measurableSet_Iic
      (measure_ne_top _ _) (fun z hz => by
        have hz' : z ≤ -d := hz
        nlinarith [mul_nonneg (show 0 ≤ -d-z by linarith) (show 0 ≤ d-z by linarith)])
      hi.integrableOn
    exact h₁.trans (setIntegral_le_integral hi (ae_of_all μ fun z => sq_nonneg z))
  exact (le_div_iff₀ (pow_pos hd 2)).mpr (by linarith only [hsecond,hle,mul_comm (μ.real (Iic (-d))) (d^2)])

end Diffuse
