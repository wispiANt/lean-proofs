module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-! A one-sided Poisson perturbation at fixed uncentered threshold (§5.1). -/

open ProbabilityTheory MeasureTheory Filter
open scoped NNReal ProbabilityTheory Topology

noncomputable section

namespace Diffuse

/-- Truncating a single Poisson perturbation after one jump has an explicit
quadratic remainder, uniformly over all tests with values in the unit interval. -/
theorem poisson_one_jump_remainder (r : ℝ≥0) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    let first := Real.exp (-(r : ℝ)) * (f 0 + (r : ℝ) * f 1)
    0 ≤ (∫ n, f n ∂poissonMeasure r) - first ∧
      (∫ n, f n ∂poissonMeasure r) - first ≤ (r : ℝ) ^ 2 / 2 := by
  intro first
  let q (n : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial
  have hq : Summable q := (hasSum_one_poissonMeasure r).summable
  have hqsum : ∑' n, q n = 1 := (hasSum_one_poissonMeasure r).tsum_eq
  have hq₀ (n : ℕ) : 0 ≤ q n := by dsimp [q]; positivity
  have hfint : Integrable f (poissonMeasure r) := by
    exact memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ (fun n => by rw [Real.norm_of_nonneg (hf n).1]; exact (hf n).2))
      |>.integrable le_top
  have hsum : Summable (fun n => q n * f n) :=
    (hasSum_integral_poissonMeasure hfint).summable
  have htail : Summable (fun n => q (n + 2) * f (n + 2)) :=
    (summable_nat_add_iff 2).mpr hsum
  have hQ : Summable (fun n => (r : ℝ) ^ 2 / 2 * q n) := hq.mul_left _
  have hdom (n : ℕ) : q (n + 2) * f (n + 2) ≤ (r : ℝ) ^ 2 / 2 * q n := by
    calc
      _ ≤ q (n + 2) := mul_le_of_le_one_right (hq₀ _) (hf _).2
      _ ≤ _ := by
        have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
        dsimp [q]
        rw [Nat.factorial_succ, Nat.factorial_succ, pow_add]
        push_cast
        rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
        have hfac : 2 * (n.factorial : ℝ) ≤ (n + 2 : ℝ) * ((n + 1 : ℝ) * n.factorial) := by
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity) hn.le,
            mul_nonneg (sq_nonneg (n : ℝ)) hn.le]
        calc
          _ ≤ Real.exp (-(r : ℝ)) * ((r : ℝ) ^ n * (r : ℝ) ^ 2) / (2 * n.factorial) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
          _ = (r : ℝ) ^ 2 / 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) := by ring
  have hdecomp : (∫ n, f n ∂poissonMeasure r) - first =
      ∑' n, q (n + 2) * f (n + 2) := by
    rw [integral_poissonMeasure' hfint]
    change (∑' n, q n * f n) - first = _
    rw [← hsum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [first, q]
    norm_num
    ring
  rw [hdecomp]
  exact ⟨tsum_nonneg (fun n => mul_nonneg (hq₀ _) (hf _).1),
    (htail.tsum_le_tsum hdom hQ).trans_eq (by rw [tsum_mul_left, hqsum, mul_one])⟩

/-- One-sided derivative of the Poisson perturbation at zero intensity.
For a jump of size (w) take (f(k)=F(b-kw)). -/
theorem poisson_one_jump_derivative (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    HasDerivWithinAt (fun r : ℝ => ∫ n, f n ∂poissonMeasure r.toNNReal)
      (f 1 - f 0) (Set.Ioi 0) 0 := by
  let F (r : ℝ) := ∫ n, f n ∂poissonMeasure r.toNNReal
  let A (r : ℝ) := Real.exp (-r) * (f 0 + r * f 1)
  have ha : HasDerivAt A (f 1 - f 0) 0 := by
    have h₁ := (hasDerivAt_id (0 : ℝ)).neg.exp
    have h₂ := ((hasDerivAt_id (0 : ℝ)).mul_const (f 1)).const_add (f 0)
    have h := h₁.mul h₂
    change HasDerivAt A _ 0 at h
    simpa [sub_eq_add_neg, add_comm] using h
  have hb (r : ℝ) (hr : 0 ≤ r) : 0 ≤ F r - A r ∧ F r - A r ≤ r ^ 2 / 2 := by
    simpa [F, A, Real.coe_toNNReal _ hr] using poisson_one_jump_remainder r.toNNReal f hf
  have hzero : (F - A) 0 = 0 := by
    have h := hb 0 le_rfl
    exact le_antisymm (by simpa using h.2) h.1
  have hrem : HasDerivWithinAt (F - A) 0 (Set.Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Set.Ioi 0 by simp)]
    have hlim : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_id.div_const (2 : ℝ)).continuousAt (x := (0 : ℝ))))
    apply squeeze_zero' _ _ hlim
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      simp only [slope, sub_zero, hzero, vsub_eq_sub, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hr.le) (hb r hr.le).1
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      simp only [slope, sub_zero, hzero, vsub_eq_sub, smul_eq_mul]
      rw [← div_eq_inv_mul, div_le_iff₀ hr]
      exact (hb r hr.le).2.trans_eq (by ring)
  convert hrem.add (ha.hasDerivWithinAt (s := Set.Ioi 0)) using 1
  · ext r
    exact (sub_add_cancel (F r) (A r)).symm
  · rw [zero_add]

end Diffuse
