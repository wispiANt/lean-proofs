module

public import Joined.WindowMerge.GaussianSmoothing
public import Joined.WindowMerge.ProbabilityMesh

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
namespace WindowMerge
open scoped NNReal in
open Filter Topology ProbabilityTheory in
theorem score_cutoff_test_agreement {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (V J W : ∀ n, Ω n → ℝ)
    (P : ∀ n, Ω n → Prop) (z p : ℝ) (hp : 1 ≤ p)
    (v : ℝ≥0) (hv : v ≠ 0) (hW : ∀ n, Measurable (W n))
    (hl : Tendsto (fun n => (μ n).map (W n)) atTop
      (𝓝 (⟨gaussianReal (-z) v,inferInstance⟩ : ProbabilityMeasure ℝ)))
    (hw : ∀ δ > 0, Tendsto (fun n => (μ n : Measure (Ω n)).real
      {x | δ < |W n x-(V n x-z)|}) atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, ∀ x, (z < J n x → P n x) ∧ (P n x → z ≤ J n x))
    (hi : ∀ n, Integrable (fun x => |J n x-V n x|^p) (μ n : Measure (Ω n)))
    (hj : Tendsto (fun n => ∫ x, |J n x-V n x|^p ∂(μ n : Measure (Ω n))) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n : Measure (Ω n)).real {x | ¬ (P n x ↔ 0 ≤ W n x)})
      atTop (𝓝 0) := by
  let ν (n) := (μ n : Measure (Ω n))
  haveI (n : ℕ) : IsProbabilityMeasure (ν n) := inferInstanceAs (IsProbabilityMeasure (μ n : Measure (Ω n)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := 2*(Real.sqrt (2*Real.pi*v))⁻¹+1
  have hC : 0 < C := by unfold C; positivity
  let d := ε/(6*C)
  have hd : 0 < d := by unfold d; positivity
  let A (n) := {x | d < |W n x-(V n x-z)|}
  let B (n) := {x | d^p ≤ |J n x-V n x|^p}
  have hb : Tendsto (fun n => (ν n).real (B n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) ?_
      (show Tendsto (fun n => (∫ x, |J n x-V n x|^p ∂ν n)/d^p) atTop (𝓝 0) by
        simpa [ν] using hj.div_const (d^p))
    intro n
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _) (hi n) _
  have hu := probability_union_zero ν A B (hw d hd) hb
  filter_upwards [hc,hu.eventually_lt_const (half_pos hε),
    gaussian_interval_eventually μ W hW (-z) v hv hl (2*d) (by positivity)] with n hn h₁ h₂
  let E := W n ⁻¹' Icc (-(2*d)) (2*d)
  have hs : {x | ¬ (P n x ↔ 0 ≤ W n x)} ⊆ A n ∪ B n ∪ E := by
    intro x hx
    by_contra he
    simp only [A,B,E,mem_union,mem_setOf,mem_preimage,mem_Icc,not_or,not_lt,not_le] at he
    have h₃ := abs_le.mp he.1.1
    have h₄ := abs_lt.mp ((Real.rpow_lt_rpow_iff (abs_nonneg _) hd.le (by linarith : 0 < p)).mp he.1.2)
    apply hx
    constructor
    · intro h
      have := (hn x).2 h
      by_contra! hn'
      exact he.2 ⟨by linarith,by linarith⟩
    · intro h
      apply (hn x).1
      by_contra! hn'
      exact he.2 ⟨by linarith,by linarith⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt ((measureReal_mono hs).trans (measureReal_union_le _ _)) ?_
  have hd' : C*(2*d) = ε/3 := by unfold d; field_simp; ring
  change (ν n).real E ≤ C*(2*d) at h₂
  change (ν n).real (A n ∪ B n)+(ν n).real E < ε
  linarith
end WindowMerge
