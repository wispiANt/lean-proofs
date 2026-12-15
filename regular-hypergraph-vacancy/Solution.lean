module

public import Lee
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

public section

/-! # Lee, Question 9.2, arXiv:2611.17197, p. 56

All thresholds are chosen before the vertex set and the hypergraph.
The weighted error is uniform also in the activity on a compact interval.
The mean is for the uniform distribution on all matchings.
-/

namespace Lee
open Filter
open scoped Topology

/-- Two-sided quantitative estimate for the logarithm of the partition function. -/
theorem weighted_count {k : ℕ} (hk : 3 ≤ k) {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) :
    CountBound k lo hi :=
  count hk hlo hle

/-- The count error is little-oh of the vacancy scale, uniformly in the order. -/
theorem weighted_asymptotic {k : ℕ} (hk : 3 ≤ k) {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {α : Type} [DecidableEq α]
      (V : Finset α) (H : Finset (Finset α)), Regular V H k d →
      ∀ z ∈ Set.Icc lo hi, |Real.log (Z H z) - V.card * pressure k d z| ≤
        ε * (V.card * scale k d) := by
  obtain ⟨C,_,h⟩ := weighted_count hk hlo hle
  have ht : Tendsto (fun d => C * (error k d / scale k d)) atTop (𝓝 0) := by
    simpa using (error_ratio_limit hk).const_mul C
  filter_upwards [h,ht.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with d hd hu hd'
  intro α inst V H g z hz
  refine (hd V H g z hz).trans ?_
  rw [← mul_div_assoc,div_lt_iff₀ (scale_pos k hd')] at hu
  rw [mul_right_comm C, mul_comm (V.card : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu.le (by positivity)

/-- Relative mean error at most a constant times the square root of the
ratio of the weighted count error scale to the vacancy scale. -/
theorem mean_quantitative {k : ℕ} (hk : 3 ≤ k) : VacancyBound k :=
  quantitative_of_count hk (weighted_count hk (by norm_num) (by norm_num))

/-- An affirmative answer to Question 9.2 with no restriction on the order. -/
theorem question_9_2 {k : ℕ} (hk : 3 ≤ k) : Question92 k :=
  asymptotic_of_quantitative hk (mean_quantitative hk)


/-- Closed forms of the relative error for the two ranges of uniformity. -/
theorem mean_rate {k : ℕ} (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ {α : Type} [DecidableEq α]
      (V : Finset α) (H : Finset (Finset α)), Regular V H k d →
      |mean V H - V.card * scale k d| ≤ C *
        (if k = 3 then (d : ℝ)^(-1/12 : ℝ) * Real.log d
         else (d : ℝ)^(-1/(2*k*(k-1 : ℝ)))) * (V.card * scale k d) := by
  obtain ⟨C,hC,h⟩ := mean_quantitative hk
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with d hd hd'
  intro α inst V H g
  refine (hd V H g).trans_eq ?_
  have hp : (0 : ℝ) < d := by positivity
  congr 2
  by_cases he : k = 3
  · subst k
    have hl := Real.log_nonneg (by exact_mod_cast hd' : (1 : ℝ) ≤ d)
    simp only [error,scale,ite_true]
    rw [mul_comm, mul_div_assoc, ← Real.rpow_sub hp, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hl,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,mul_comm]
    norm_num
  · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have h₁ : 0 < (k : ℝ)-1 := by linarith
    have h₂ : 0 < (k : ℝ) := by linarith
    simp only [error,scale,he,ite_false]
    rw [← Real.rpow_sub hp,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    congr 1
    field_simp
    ring

end Lee
