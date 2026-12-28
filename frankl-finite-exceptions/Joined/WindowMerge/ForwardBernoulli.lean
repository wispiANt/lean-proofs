module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

namespace WindowMerge

private theorem bernoulli_increment_memLp (p : Set.Icc (0 : ℝ) 1) (g : ℝ) :
    MemLp (fun b : Bool => if b = true then g else 0) 2
      (bernoulliMeasure true false p) := by
  refine MemLp.of_bound ?_ |g| ?_
  · exact (show Measurable (fun b : Bool => if b = true then g else 0) from
      Measurable.of_discrete).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun b => by cases b <;> simp [Real.norm_eq_abs]

/-- Conditional on the ordered reference pairs, each forward exchange is a
Bernoulli mark and the conditional variance is the sum of its contributions. -/
theorem forward_bernoulli_variance {ι : Type*} [Fintype ι]
    (p : ι → Set.Icc (0 : ℝ) 1) (g : ι → ℝ) :
    variance (∑ i, fun b : ι → Bool => if b i = true then g i else 0)
      (Measure.pi (fun i => bernoulliMeasure true false (p i))) =
    ∑ i, (p i : ℝ)*(1-p i)*(g i)^2 := by
  rw [variance_sum_pi (fun i => bernoulli_increment_memLp (p i) (g i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [variance_eq_sub (bernoulli_increment_memLp (p i) (g i))]
  simp only [integral_bernoulliMeasure, Pi.pow_apply, ite_true, Bool.false_eq_true, ite_false, zero_pow
    (by norm_num : (2 : ℕ) ≠ 0), smul_eq_mul, mul_zero, add_zero]
  ring

/-- Bounded mark probabilities give the conditional variance bound in
§12.4(a) for arbitrary score gaps of the second linear statistic. -/
theorem forward_bernoulli_variance_upper {ι : Type*} [Fintype ι]
    (p : ι → Set.Icc (0 : ℝ) 1) (g : ι → ℝ) (u : ℝ)
    (hu : ∀ i, (p i : ℝ) ≤ u) :
    variance (∑ i, fun b : ι → Bool => if b i = true then g i else 0)
      (Measure.pi (fun i => bernoulliMeasure true false (p i))) ≤
    u * ∑ i, (g i)^2 := by
  rw [forward_bernoulli_variance, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (mul_le_of_le_one_right (p i).2.1 (sub_le_self _ (p i).2.1)).trans (hu i)

/-- At positive displacement a mark probability is the positive score gap
times the rate. Its bound is uniform in the second score. -/
theorem forward_exchange_conditional_variance {ι : Type*} [Fintype ι]
    (Δv Δg : ι → ℝ) (c τ : ℝ)
    (hc : 0 ≤ c) (hτ : 0 ≤ τ) (hclip : 2*c*τ ≤ 1)
    (hΔ : ∀ i, Δv i ≤ 2*τ) :
    let p : ι → Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨c * max (Δv i) 0, mul_nonneg hc (le_max_right _ _), by
        calc
          _ ≤ c*(2*τ) := mul_le_mul_of_nonneg_left
            (max_le (hΔ i) (mul_nonneg (by norm_num) hτ)) hc
          _ = 2*c*τ := by ring
          _ ≤ 1 := hclip⟩
    variance (∑ i, fun b : ι → Bool => if b i = true then Δg i else 0)
      (Measure.pi (fun i => bernoulliMeasure true false (p i))) ≤
        2*c*τ * ∑ i, (Δg i)^2 := by
  intro p
  apply forward_bernoulli_variance_upper
  intro i
  change c * max (Δv i) 0 ≤ 2*c*τ
  rw [show 2*c*τ = c*(2*τ) by ring]
  exact mul_le_mul_of_nonneg_left (max_le (hΔ i) (by positivity)) hc

/-- Conditional mean square around a deterministic center separates the
Bernoulli exchange variance and the squared conditional bias. -/
theorem forward_bernoulli_mean_square {ι : Type*} [Fintype ι]
    (p : ι → Set.Icc (0 : ℝ) 1) (g : ι → ℝ) (m : ℝ) :
    (∫ b : ι → Bool, ((∑ i, if b i = true then g i else 0)-m)^2
      ∂(Measure.pi (fun i => bernoulliMeasure true false (p i)))) =
    (∑ i, (p i : ℝ)*(1-p i)*(g i)^2) + ((∑ i, (p i : ℝ)*g i)-m)^2 := by
  let η (i : ι) := bernoulliMeasure true false (p i)
  let μ := Measure.pi η
  let X (i : ι) (b : Bool) := if b = true then g i else 0
  let Y (b : ι → Bool) := ∑ i, X i (b i)
  let Z (b : ι → Bool) := Y b-m
  have hY : MemLp Y 2 μ :=
    memLp_finsetSum _ fun i _ =>
      (bernoulli_increment_memLp (p i) (g i)).comp_measurePreserving (measurePreserving_eval η i)
  have hZ : MemLp Z 2 μ := hY.sub (memLp_const m)
  have hmean : (∫ b, Y b ∂μ) = ∑ i, (p i : ℝ)*g i := by
    have hint (i : ι) : Integrable (fun b => X i (b i)) μ :=
      ((bernoulli_increment_memLp (p i) (g i)).comp_measurePreserving
        (measurePreserving_eval η i)).integrable (by norm_num)
    unfold Y
    rw [integral_finsetSum _ fun i _ => hint i]
    apply Finset.sum_congr rfl
    intro i _
    have hpres := measurePreserving_eval η i
    have hmeas : Measurable (X i) := Measurable.of_discrete
    rw [← integral_map hpres.measurable.aemeasurable hmeas.aestronglyMeasurable, hpres.map_eq]
    simp [η, X, integral_bernoulliMeasure, smul_eq_mul]
  have hZmean : (∫ b, Z b ∂μ) = (∑ i, (p i : ℝ)*g i)-m := by
    unfold Z
    rw [integral_sub (hY.integrable (by norm_num)) (integrable_const m), hmean, integral_const]
    simp [μ]
  have hv : variance Z μ = ∑ i, (p i : ℝ)*(1-p i)*(g i)^2 := by
    rw [show Z = fun b => Y b-m by rfl, variance_sub_const hY.aestronglyMeasurable]
    have hsum : Y = ∑ i, fun b : ι → Bool => if b i = true then g i else 0 := by
      funext b
      simp only [Y, X, Finset.sum_apply]
    rw [hsum]
    exact forward_bernoulli_variance p g
  rw [variance_eq_sub hZ, hZmean] at hv
  change (∫ b, Z b ^ 2 ∂μ) = _
  simp only [Pi.pow_apply] at hv
  linarith

end WindowMerge
