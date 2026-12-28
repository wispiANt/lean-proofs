module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

/-- The degree-i coefficient of the curvature operator on even functions
is at most one half, uniformly in the range of the disjoint-row parameter. -/
theorem curvature_derivative_contraction (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1/2)
    (i : ℕ) (hi : 2 ≤ i) :
    2 * ((1 - a)/2)^i + a^i ≤ 1/2 := by
  have hb : 0 ≤ (1 - a)/2 := by linarith
  have hp := pow_le_pow_of_le_one ha (show a ≤ 1 by linarith) hi
  have hq := pow_le_pow_of_le_one hb (show (1 - a)/2 ≤ 1 by linarith) hi
  have h := mul_le_mul_of_nonneg_left ha₁ ha
  nlinarith

/-- Conditioning each summand on one of the two central rows yields the
operator in the curvature identity. The identities for partner and
aggregate means are the finite disintegrations of the corresponding
pair averages. -/
theorem curvature_pair_operator {Ω α : Type*} (S : Finset Ω) (R : Finset α)
    (μ : Ω → ℝ) (ν : α → ℝ) (u v : Ω → α)
    (G T P H : α → ℝ) (A Z : Ω → ℝ)
    (horth : ∑ x ∈ S, μ x * Z x * (G (u x) + G (v x) - A x) = 0)
    (hsym : ∑ x ∈ S, μ x * T (v x) * (G (u x) + G (v x) - A x) =
      ∑ x ∈ S, μ x * T (u x) * (G (u x) + G (v x) - A x))
    (hmean : ∑ x ∈ S, μ x * T (u x) * G (u x) = ∑ y ∈ R, ν y * T y * G y)
    (hpartner : ∑ x ∈ S, μ x * T (u x) * G (v x) = ∑ y ∈ R, ν y * T y * P y)
    (haggregate : ∑ x ∈ S, μ x * T (u x) * A x = ∑ y ∈ R, ν y * T y * H y) :
    (∑ x ∈ S, μ x * (Z x + T (u x) + T (v x)) * (G (u x) + G (v x) - A x)) =
      2 * ∑ y ∈ R, ν y * T y * (G y + P y - H y) := by
  have h (x : Ω) :
      μ x * (Z x + T (u x) + T (v x)) * (G (u x) + G (v x) - A x) =
        μ x * Z x * (G (u x) + G (v x) - A x) +
        μ x * T (u x) * (G (u x) + G (v x) - A x) +
        μ x * T (v x) * (G (u x) + G (v x) - A x) := by ring
  simp only [h, sum_add_distrib, horth, zero_add, hsym]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    hmean, hpartner, haggregate]
  ring

/-- The Neumann inverse used in the curvature argument, once the
operator acts on a complete normed space of centred functions. -/
theorem curvature_neumann_inverse {R : Type*} [NormedRing R] [NormOneClass R]
    [CompleteSpace R] (T : R) (hT : ‖T‖ ≤ 1/2) :
    (1 - T) * (∑' i : ℕ, T^i) = 1 ∧ ‖∑' i : ℕ, T^i‖ ≤ 2 := by
  have ht : ‖T‖ < 1 := by linarith
  refine ⟨mul_neg_geom_series T ht, ?_⟩
  have h := tsum_geometric_le_of_norm_lt_one T ht
  rw [norm_one, sub_self, zero_add] at h
  exact h.trans (by
    rw [← one_div, div_le_iff₀ (sub_pos.mpr ht)]
    linarith)

end WindowTree
