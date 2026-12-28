module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Slice
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import FixedProof.Last.Proj
public import FixedProof.Greedy.Tilt
public import Joined.LastTools.Moments

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last
open LastTools

/-- A uniform sample from a centred side has score variance at most the
sample fraction times the side's squared norm. -/
theorem side_score_second_moment {n m : ℕ} {I A : Finset (Fin n)}
    (hI : IsSide n m I) (hA : A ⊆ I) (size : 1 < I.card)
    {c : Fin n → ℝ} (hcent : lin c I = 0) :
    avg n m (fun σ => lin c (σ • A) ^ 2) ≤
      ((A.card : ℝ) / I.card) * ∑ x ∈ I, c x ^ 2 := by
  rw [avg_side hI hA (fun X => lin c X ^ 2)]
  change smean I A.card (fun X => (∑ x ∈ X, c x) ^ 2) ≤ _
  rw [smean_sq (card_le_card hA) hcent]
  by_cases hz : A.card = 0
  · simp [hz]
  have a1 : (1 : ℝ) ≤ A.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have I1 : (1 : ℝ) < I.card := by exact_mod_cast size
  have I0 : (0 : ℝ) < I.card := by linarith only [I1]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [div_le_div_iff₀ (mul_pos I0 (by linarith)) I0]
  nlinarith only [mul_le_mul_of_nonneg_left (show (I.card : ℝ) - A.card ≤ I.card - 1 by
    linarith only [a1]) (show 0 ≤ (A.card : ℝ) * I.card by positivity)]

/-- The same second-moment bound for a score change from adding labels
on one side of the cut and removing labels on the other side. -/
theorem exchanged_score_second_moment {n m : ℕ} {A B : Finset (Fin n)}
    (hA : A ⊆ inside n m) (hB : B ⊆ (inside n m)ᶜ)
    (mi : 1 < (inside n m).card) (mo : 1 < ((inside n m)ᶜ).card)
    {c : Fin n → ℝ} (hcent : Centred m c) :
    avg n m (fun σ => (lin c (σ • A) - lin c (σ • B)) ^ 2) ≤
      ((A.card : ℝ) / (inside n m).card) * ∑ x ∈ inside n m, c x ^ 2 +
      ((B.card : ℝ) / ((inside n m)ᶜ).card) * ∑ x ∈ (inside n m)ᶜ, c x ^ 2 := by
  have a0 : avg n m (fun σ => lin c (σ • A)) = 0 := by
    rw [avg_side (.inl rfl) hA (lin c)]
    change smean (inside n m) A.card (fun X => ∑ x ∈ X, c x) = 0
    have hsum : ∑ x ∈ inside n m, c x = 0 := hcent.1
    rw [smean_linear (card_le_card hA), hsum, mul_zero]
  have ab0 : avg n m (fun σ => lin c (σ • A) * lin c (σ • B)) = 0 := by
    rw [avg_indep hA hB (lin c) (lin c), a0, zero_mul]
  have eq : avg n m (fun σ => (lin c (σ • A) - lin c (σ • B)) ^ 2) =
      avg n m (fun σ => lin c (σ • A) ^ 2) + avg n m (fun σ => lin c (σ • B) ^ 2) := by
    simp only [sub_sq, mul_assoc, avg_add, avg_sub, avg_mul, ab0, mul_zero, sub_zero]
  rw [eq]
  exact add_le_add (side_score_second_moment (.inl rfl) hA mi hcent.1)
    (side_score_second_moment (.inr rfl) hB mo hcent.2)

end Last
