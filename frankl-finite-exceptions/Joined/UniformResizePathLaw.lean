module

public import Joined.ConditionalKernelTelescoping
public import Joined.ContainingShrinkExchange
public import Joined.ResizeRankContraction

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Actual sequential addition from a uniform containing draw gives
the same law as direct sampling at the final size. -/
theorem containing_growth_path_law {n d N : ℕ} (X : Row n) (hX : X.card ≤ d)
    (hFit : d+N ≤ n) (F : Row n → ℝ) :
    (𝔼 A ∈ (slice n d).filter (X ⊆ ·),
      backwardTest (fun _ => growOneMean) F N 0 A) =
      𝔼 A ∈ (slice n (d+N)).filter (X ⊆ ·), F A := by
  let P (i : ℕ) (f : Row n → ℝ) := 𝔼 A ∈ (slice n (d+i)).filter (X ⊆ ·), f A
  have hZero (i : ℕ) (hi : i ∈ range N) (f : Row n → ℝ) :
      P i (growOneMean f) - P (i+1) f = 0 := by
    have hi' := mem_range.mp hi
    have h := containing_grow_one X (show X.card ≤ d+i by omega) (show d+i < n by omega) f
    apply sub_eq_zero.mpr
    simpa only [P,← Nat.add_assoc,growOneMean] using h
  have H := conditional_kernel_telescoping (fun _ => growOneMean) P F N
  rw [sum_eq_zero (fun i hi => hZero i hi _)] at H
  simpa only [P,Nat.add_zero] using sub_eq_zero.mp H

/-- Actual sequential deletion from a uniform draw in a fixed
population gives the same law as direct sampling at the final size. -/
theorem population_shrink_path_law {n d N : ℕ} (X : Row n)
    (hN : N ≤ d) (hFit : d ≤ X.card) (F : Row n → ℝ) :
    (𝔼 A ∈ X.powersetCard d,
      backwardTest (fun _ => dropOneMean) F N 0 A) =
      𝔼 A ∈ X.powersetCard (d-N), F A := by
  let P (i : ℕ) (f : Row n → ℝ) := 𝔼 A ∈ X.powersetCard (d-i), f A
  have hZero (i : ℕ) (hi : i ∈ range N) (f : Row n → ℝ) :
      P i (dropOneMean f) - P (i+1) f = 0 := by
    have hi' := mem_range.mp hi
    have h := expect_drop_population (k := d-(i+1)) X (show d-(i+1) < X.card by omega) f
    have hRank : d-(i+1)+1 = d-i := by omega
    rw [hRank] at h
    apply sub_eq_zero.mpr
    exact h
  have H := conditional_kernel_telescoping (fun _ => dropOneMean) P F N
  rw [sum_eq_zero (fun i hi => hZero i hi _)] at H
  simpa only [P,Nat.sub_zero] using sub_eq_zero.mp H

end WindowRanks
