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
public import Joined.LastTools.Moments

@[expose] public section

open Finset
open scoped BigOperators

namespace Last
open LastTools

/-- On either side of the cut, after excluding a prescribed label, the
remaining labels are sampled uniformly. For a centred score, their
expected sum is a scalar multiple of that label's score. -/
theorem side_mean_without_label {α : Type*} [DecidableEq α]
    (I : Finset α) {x : α} (hx : x ∈ I) (c : α → ℝ)
    (centre : ∑ y ∈ I, c y = 0) {k : ℕ} (fit : k ≤ (I.erase x).card) :
    smean (I.erase x) k (fun X => ∑ y ∈ X, c y) =
      -((k : ℝ) / (I.erase x).card) * c x := by
  have sum : ∑ y ∈ I.erase x, c y = -c x := by
    rw [sum_erase_eq_sub hx, centre, zero_sub]
  rw [smean_linear fit, sum, mul_neg, neg_mul]

/-- When the same label is prescribed to be included, exactly one copy
of its score is added to the mean of the sample from the remaining labels. -/
theorem side_mean_with_label {α : Type*} [DecidableEq α]
    (I : Finset α) {x : α} (hx : x ∈ I) (c : α → ℝ)
    (centre : ∑ y ∈ I, c y = 0) {k : ℕ} (fit : k ≤ (I.erase x).card) :
    smean (I.erase x) k (fun X => ∑ y ∈ insert x X, c y) =
      (1 - (k : ℝ) / (I.erase x).card) * c x := by
  change (𝔼 X ∈ powersetCard k (I.erase x), ∑ y ∈ insert x X, c y) = _
  have eq : (𝔼 X ∈ powersetCard k (I.erase x), ∑ y ∈ insert x X, c y) =
      𝔼 X ∈ powersetCard k (I.erase x), (c x + ∑ y ∈ X, c y) := by
    refine expect_congr rfl fun X hX => sum_insert ?_
    exact fun hxX => notMem_erase _ _ ((mem_powersetCard.mp hX).1 hxX)
  rw [eq, expect_add_distrib, expect_const (powersetCard_nonempty.mpr fit), ← smean,
    side_mean_without_label I hx c centre fit]
  ring

end Last
