module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

/-- The local certificate in §25.1. In a failing pool, any partition with
at most one rejected row has at least one interior rejection. If partitions
with two or more rejected rows have mass at most one half, the conditional
mean of the interior fraction is at least `1 / (2 * b)`. -/
theorem conditionalInterior_lower (P : Finset Ω) (weight : Ω → ℝ)
    (rejected interior : Ω → ℕ) (b : ℝ) (hb : 0 < b)
    (hweight : ∀ A ∈ P, 0 ≤ weight A) (hnorm : ∑ A ∈ P, weight A = 1)
    (hpair : (∑ A ∈ P.filter (fun A => 2 ≤ rejected A), weight A) ≤ 1 / 2)
    (hfail : ∀ A ∈ P, rejected A ≤ 1 → 1 ≤ interior A) :
    1 / (2 * b) ≤ (∑ A ∈ P, weight A * (interior A : ℝ)) / b := by
  have hpoint (A : Ω) (hA : A ∈ P) :
      weight A ≤ weight A * (interior A : ℝ) + (if 2 ≤ rejected A then weight A else 0) := by
    by_cases htwo : 2 ≤ rejected A
    · rw [ite_eq_left htwo]
      have hwA := hweight A hA
      linarith [show 0 ≤ weight A * (interior A : ℝ) by positivity]
    · rw [ite_eq_right htwo, add_zero]
      have hi : (1 : ℝ) ≤ interior A := by exact_mod_cast hfail A hA (by omega)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hi (hweight A hA)
  have htotal := sum_le_sum hpoint
  rw [hnorm, sum_add_distrib, ← sum_filter] at htotal
  have hsplit : (1 : ℝ) / (2 * b) = (1 / 2) / b := by ring
  rw [hsplit]
  exact div_le_div_of_nonneg_right (by linarith) hb.le

/-- The two exceptional events in §25.1. If a pool fails and the conditional
probability of two or more rejected rows is at most one half, the
conditional mass of interior rejections is at least `1 / (2 * b)`.
This estimate uses the unconditional pair-count and variance bounds. -/
theorem badPool_probability_bound (P : Finset Ω) (weight twoRejected interior : Ω → ℝ)
    (Fails : Ω → Prop) [DecidablePred Fails] (b δ μ pairBound varianceBound : ℝ)
    (hb : 0 < b)
    (hweight : ∀ A ∈ P, 0 ≤ weight A)
    (htwo : ∀ A ∈ P, 0 ≤ twoRejected A)
    (hnorm : ∑ A ∈ P, weight A = 1)
    (hmean : μ ≤ δ)
    (hpair : (∑ A ∈ P, weight A * twoRejected A) ≤ pairBound)
    (hvar : (∑ A ∈ P, weight A * (interior A - μ)^2) ≤ varianceBound)
    (hcert : ∀ A ∈ P, Fails A → twoRejected A ≤ 1 / 2 → 1 / (2 * b) ≤ interior A) :
    (∑ A ∈ P.filter Fails, weight A) ≤
      16 * b^2 * varianceBound + 2 * pairBound + 16 * b^2 * δ^2 := by
  have hp0 : 0 ≤ pairBound :=
    (sum_nonneg fun A hA => mul_nonneg (hweight A hA) (htwo A hA)).trans hpair
  have hv0 : 0 ≤ varianceBound :=
    (sum_nonneg fun A hA => mul_nonneg (hweight A hA) (sq_nonneg _)).trans hvar
  by_cases hsmall : 4 * b * δ ≤ 1
  · have hδle : δ ≤ 1 / (4 * b) := by
      rw [le_div_iff₀ (show 0 < 4 * b by positivity)]
      linarith
    have hpoint : ∀ A ∈ P, (if Fails A then weight A else 0) ≤
        16 * b^2 * (weight A * (interior A - μ)^2) + 2 * (weight A * twoRejected A) := by
      intro A hA
      have hwA := hweight A hA
      have htA := htwo A hA
      have h1 : 0 ≤ 16 * b^2 * (weight A * (interior A - μ)^2) := by positivity
      have h2 : 0 ≤ 2 * (weight A * twoRejected A) := by positivity
      by_cases hf : Fails A
      · rw [ite_eq_left hf]
        by_cases ht : twoRejected A ≤ 1 / 2
        · have hint := hcert A hA hf ht
          have hid : 1 / (2 * b) = 2 * (1 / (4 * b)) := by ring
          rw [hid] at hint
          have hl : 1 / (4 * b) ≤ interior A - μ := by linarith
          have hscaled : 1 ≤ (4 * b) * (interior A - μ) := by
            have := (div_le_iff₀ (show 0 < 4 * b by positivity)).mp hl
            linarith
          have hsquare : 1 ≤ (4 * b * (interior A - μ)) ^ 2 := by
            nlinarith [sq_nonneg (4 * b * (interior A - μ) - 1)]
          have := mul_le_mul_of_nonneg_left hsquare (hweight A hA)
          nlinarith
        · have hh : 1 ≤ 2 * twoRejected A := by linarith
          have := mul_le_mul_of_nonneg_left hh (hweight A hA)
          nlinarith
      · rw [ite_eq_right hf]
        exact add_nonneg h1 h2
    rw [sum_filter]
    calc
      _ ≤ ∑ A ∈ P, (16 * b^2 * (weight A * (interior A - μ)^2) +
          2 * (weight A * twoRejected A)) := sum_le_sum hpoint
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        have hV := mul_le_mul_of_nonneg_left hvar (show 0 ≤ 16 * b^2 by positivity)
        have hP := mul_le_mul_of_nonneg_left hpair (show (0 : ℝ) ≤ 2 by norm_num)
        linarith [mul_nonneg (show 0 ≤ 16 * b^2 by positivity) (sq_nonneg δ)]
  · have hlarge : 1 ≤ (4 * b * δ)^2 := by
      nlinarith [sq_nonneg (4 * b * δ - 1)]
    have hprob : (∑ A ∈ P.filter Fails, weight A) ≤ 1 := by
      rw [← hnorm]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A hA _ => hweight A hA
    have hV : 0 ≤ 16 * b^2 * varianceBound := by positivity
    linarith [show 16 * b^2 * δ^2 = (4 * b * δ)^2 by ring]

end WindowTree
