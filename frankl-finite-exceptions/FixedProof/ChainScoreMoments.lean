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
public import FixedProof.Last.RowSplit
public import FixedProof.Last.Proj
public import Joined.LastTools.Moments

@[expose] public section

open Finset LastTools
open scoped BigOperators Pointwise

namespace Last

private theorem avg_side_moment {n m : ℕ} {A I : Finset (Fin n)}
    (hs : IsSide n m I) (hA : A ⊆ I) (f : Finset (Fin n) → ℝ) :
    avg n m (fun σ => f (σ • A)) = smean I A.card f := by
  rcases hs with rfl | rfl
  · have h := avg_pair (m := m) rfl rfl hA (empty_subset ((inside n m)ᶜ))
      (fun X (_ : Finset (Fin n)) => f X)
    simpa [smean] using h
  · have h := avg_pair (m := m) rfl rfl (empty_subset (inside n m)) hA
      (fun (_ : Finset (Fin n)) Y => f Y)
    simpa [smean] using h

set_option maxHeartbeats 900000 in
/-- The uniform rank law inherits every fixed score moment from the
without-replacement estimates on the two sides (Lemma 17(b)). -/
theorem chain_score_moment {n m d : ℕ} {c : Fin n → ℝ}
    (hc : Centred m c) (k q : ℕ) (hq : 2 ≤ q) :
    avg n m (fun σ => |lin c (chain m d σ k)| ^ q) ≤
      (2 : ℝ) ^ q * (4 * momC q) * √(normSq c) ^ q := by
  let X := start n m d k
  let A := X ∩ inside n m
  let B := X \ inside n m
  have hA : A ⊆ inside n m := inter_subset_right
  have hB : B ⊆ (inside n m)ᶜ := fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have side {I D : Finset (Fin n)} (hI : IsSide n m I) (hD : D ⊆ I)
      (hi : lin c I = 0) :
      avg n m (fun σ => |lin c (σ • D)| ^ q) ≤ 2 * momC q * √(normSq c) ^ q := by
    rw [avg_side_moment hI hD (fun Z => |lin c Z| ^ q)]
    have H := smean_abs_rpow_le_norm (card_le_card hD) hi (by exact_mod_cast hq : (2 : ℝ) ≤ q)
    simp_rw [Real.rpow_natCast] at H
    refine H.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by have := momC_pos (q : ℝ); positivity)
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt _)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _ => sq_nonneg _)
  have sumPow (u v : ℝ) : |u + v| ^ q ≤ (2 : ℝ) ^ q * (|u| ^ q + |v| ^ q) := by
    have h := (abs_add_le u v).trans (show |u| + |v| ≤ 2 * max |u| |v| by
      linarith only [le_max_left |u| |v|, le_max_right |u| |v|])
    refine (pow_le_pow_left₀ (abs_nonneg _) h _).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total |u| |v| with huv | huv
    · rw [max_eq_right huv]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left huv]
      exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ avg n m (fun σ => (2 : ℝ) ^ q *
        (|lin c (σ • A)| ^ q + |lin c (σ • B)| ^ q)) := by
      apply avg_mono
      intro σ _
      rw [chain_eq]
      change |lin c (σ • X)| ^ q ≤ _
      rw [lin_split (m := m)]
      exact sumPow _ _
    _ ≤ _ := by
      rw [avg_mul, avg_add, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have H := add_le_add (side (.inl rfl) hA hc.1) (side (.inr rfl) hB hc.2)
      convert H using 1 <;> ring

end Last
