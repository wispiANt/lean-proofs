module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
open scoped BigOperators

namespace Curved

/-- The prescribed-designation mean bound controls the wrong-sign term
in Lemma 46. It suffices that the normalized and projected scores are close
in squared norm, so the designated labels can be chosen using the
normalized score. -/
theorem wrong_sign_tail {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (y y₀ : ι → ℝ) {C μ : ℝ} (hμ : 0 < μ)
    (bound : ∀ x ∈ s, -C ≤ y x)
    (prescribe : ∀ g ⊆ s, μ ≤ (g.card : ℝ) →
      -(1 / 16) * g.card ≤ ∑ x ∈ g, y x) :
    (∑ x ∈ s.filter (fun x => y₀ x < -(1 / 4)), y₀ x ^ 2) ≤
      μ * (2 * C ^ 2) + 4 * ∑ x ∈ s, (y x - y₀ x) ^ 2 := by
  classical
  let bad := s.filter fun x => y x ≤ -(1 / 8)
  have sub : bad ⊆ s := filter_subset _ _
  have small : (bad.card : ℝ) < μ := by
    by_contra! h
    have upper : (∑ x ∈ bad, y x) ≤ bad.card * (-(1 / 8)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => (mem_filter.mp hx).2
    have lower := prescribe bad sub h
    linarith only [upper, lower, h, hμ]
  have point : ∀ x ∈ s, (if y₀ x < -(1 / 4) then y₀ x ^ 2 else 0) ≤
      (if y x ≤ -(1 / 8) then 2 * C ^ 2 else 0) + 4 * (y x - y₀ x) ^ 2 := by
    intro x hx
    by_cases h₀ : y₀ x < -(1 / 4)
    · rw [ite_eq_left h₀]
      by_cases h : y x ≤ -(1 / 8)
      · rw [ite_eq_left h]
        have lower := bound x hx
        have C0 : 0 ≤ C := by linarith
        have sqC : (y x) ^ 2 ≤ C ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by rw [abs_of_nonpos (by linarith)]; linarith) 2
        nlinarith only [sqC, sq_nonneg (2 * y x - y₀ x), sq_nonneg (y x - y₀ x)]
      · rw [ite_eq_right h, zero_add]
        have hle : -y₀ x ≤ 2 * (y x - y₀ x) := by
          have := lt_of_not_ge h
          linarith only [this, h₀]
        have := pow_le_pow_left₀ (show 0 ≤ -y₀ x by linarith) hle 2
        nlinarith only [this]
    · rw [ite_eq_right h₀]
      exact add_nonneg (by split_ifs <;> positivity) (by positivity)
  rw [sum_filter]
  calc
    _ ≤ ∑ x ∈ s, ((if y x ≤ -(1 / 8) then 2 * C ^ 2 else 0) +
        4 * (y x - y₀ x) ^ 2) := sum_le_sum point
    _ = bad.card * (2 * C ^ 2) + 4 * ∑ x ∈ s, (y x - y₀ x) ^ 2 := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ :=
      add_le_add_left (mul_le_mul_of_nonneg_right small.le
        (show 0 ≤ 2 * C ^ 2 by positivity)) _

end Curved
