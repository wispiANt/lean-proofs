module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

/-- On a partition with all residuals in the inner strip and at most
one rejected row, a failing pool must contain a row in the J-interior
of the rejected strip. The wider strip absorbs the score change of a
replacement within J exchanges. -/
theorem artificial_strip_interior_of_failure {α : Type*}
    (b J : ℕ) (rows : Fin b → α) (ok : α → Prop) (res : α → ℝ)
    (cost : α → α → ℕ) (L U : ℝ)
    (hself : ∀ x, cost x x = 0)
    (hwide : ∀ i y, cost (rows i) y ≤ J → L ≤ res y ∧ res y ≤ U)
    (hone : ∀ i j, ¬ ok (rows i) → ¬ ok (rows j) → i = j)
    (hfail : ∀ target : Fin b → α, (∀ i, ok (target i)) →
      (∑ i, cost (rows i) (target i)) ≤ J → False) :
    ∃ i, ¬ ok (rows i) ∧ ∀ y, cost (rows i) y ≤ J →
      ¬ ok y ∧ L ≤ res y ∧ res y ≤ U := by
  classical
  have hbad : ∃ i, ¬ ok (rows i) := by
    by_contra! h
    exact hfail rows h (by simp [hself])
  obtain ⟨i, hi⟩ := hbad
  refine ⟨i, hi, fun y hy => ⟨?_, hwide i y hy⟩⟩
  intro hyok
  let target := Function.update rows i y
  have hgood (j : Fin b) : ok (target j) := by
    by_cases hj : j = i
    · subst j
      simpa [target] using hyok
    · rw [show target j = rows j by simp [target, hj]]
      exact Classical.byContradiction (fun hj' => hj (hone j i hj' hi))
  apply hfail target hgood
  rw [sum_eq_single i]
  · simpa [target] using hy
  · intro j _ hj
    simp [target, hj, hself]
  · simp

/-- The finite Chebyshev calculation in §31.3(4). Once typical
failing pools have interior density at least 1/(2b), their probability
is paid for by the exceptional pools, the conditional double-rejection
rate and the variance of the conditional interior density. -/
theorem artificial_small_pool_failure_bound {Ω : Type*}
    (pools : Finset Ω) (failed exceptional : Ω → Bool)
    (double density : Ω → ℝ) (b m : ℝ) (hb : 0 < b)
    (hm : m ≤ 1 / (4 * b)) (hdouble : ∀ u ∈ pools, 0 ≤ double u)
    (htyp : ∀ u ∈ pools, failed u = true → exceptional u = false →
      double u ≤ 1 / 4 → 1 / (2 * b) ≤ density u) :
    (𝔼 u ∈ pools, if failed u then (1 : ℝ) else 0) ≤
      (𝔼 u ∈ pools, if exceptional u then (1 : ℝ) else 0) +
      4 * (𝔼 u ∈ pools, double u) +
      16 * b ^ 2 * (𝔼 u ∈ pools, (density u - m) ^ 2) := by
  calc
    _ ≤ 𝔼 u ∈ pools, ((if exceptional u then (1 : ℝ) else 0) +
        4 * double u + 16 * b ^ 2 * (density u - m) ^ 2) := by
      apply expect_le_expect
      intro u hu
      have hd := hdouble u hu
      have hv : 0 ≤ 16 * b ^ 2 * (density u - m) ^ 2 := by positivity
      cases hf : failed u
      · simp only [Bool.false_eq_true, ite_false]
        positivity
      · simp only [ite_true]
        cases he : exceptional u
        · simp only [Bool.false_eq_true, ite_false, zero_add]
          by_cases hh : double u ≤ 1 / 4
          · have hs := htyp u hu hf he hh
            have htwo : 2 * b * (1 / (2 * b)) = 1 := by field_simp
            have hfour : 4 * b * (1 / (4 * b)) = 1 := by field_simp
            have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * b by positivity)
            have h₂ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * b by positivity)
            have h₃ : 1 ≤ (4 * b) * (density u - m) := by nlinarith only [h₁, h₂, htwo, hfour]
            have h₄ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h₃ 2
            nlinarith only [h₄, hd]
          · linarith only [lt_of_not_ge hh, hv]
        · simp only [ite_true]
          linarith only [hd, hv]
    _ = _ := by simp only [expect_add_distrib, ← mul_expect]

end Window.Pairs
