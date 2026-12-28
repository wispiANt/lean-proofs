module

public import FixedProof.SmoothSystems
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Finset Set Filter
open scoped ContDiff Topology

namespace Nonlinear

/-- A smooth real function constant on both tails has uniformly bounded
derivatives through any fixed finite order. -/
theorem bounded_derivatives_of_constant_tails {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hLeft : ∀ x ≤ a, f x = f a) (hRight : ∀ x ≥ b, f x = f b)
    (N : ℕ) : ∃ C > 0, ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  have hb (k : ℕ) : ∃ C : ℝ, ∀ x ∈ Icc a b, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
    have h : Continuous (fun x => ‖iteratedFDeriv ℝ k f x‖) :=
      (hf.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image h.continuousOn
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  choose B hB using hb
  let C := 1 + |f a| + |f b| + ∑ k ∈ range (N + 1), |B k|
  have c : 0 < C := by dsimp [C]; positivity
  refine ⟨C, c, ?_⟩
  intro k hk x
  have cs : 0 ≤ ∑ k ∈ range (N + 1), |B k| := sum_nonneg fun _ _ => abs_nonneg _
  have tailBound (v : ℝ) (hv : |v| ≤ C) (h : f =ᶠ[𝓝 x] fun _ => v) :
      ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
    have he := h.iteratedFDeriv (𝕜 := ℝ) k
    rw [he.eq_of_nhds]
    cases k with
    | zero => rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    | succ n => simp [iteratedFDeriv_const_of_ne, c.le]
  by_cases hx : x ∈ Icc a b
  · have kC : |B k| ≤ ∑ l ∈ range (N + 1), |B l| :=
      single_le_sum (fun l _ => abs_nonneg (B l)) (mem_range.mpr (Nat.lt_succ_of_le hk))
    exact (hB k x hx).trans (le_abs_self _ |>.trans (kC.trans (by dsimp [C]; linarith only [abs_nonneg (f a), abs_nonneg (f b)])))
  · by_cases ha : x < a
    · apply tailBound (f a) (by dsimp [C]; linarith only [abs_nonneg (f b), cs])
      filter_upwards [gt_mem_nhds ha] with z hz
      exact hLeft z hz.le
    · have hbx : b < x := lt_of_not_ge fun h => hx ⟨not_lt.mp ha, h⟩
      apply tailBound (f b) (by dsimp [C]; linarith only [abs_nonneg (f a), cs])
      filter_upwards [lt_mem_nhds hbx] with z hz
      exact hRight z hz.le

theorem saturation_bounded_derivatives (N : ℕ) :
    ∃ C > 0, ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k saturation x‖ ≤ C :=
  bounded_derivatives_of_constant_tails smooth_saturation
    (fun _ h => saturation_lower_tail h) (fun _ h => saturation_upper_tail h) N

theorem smoothTransition_bounded_derivatives (N : ℕ) :
    ∃ C > 0, ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k Real.smoothTransition x‖ ≤ C :=
  bounded_derivatives_of_constant_tails Real.smoothTransition.contDiff
    (fun _ h => (Real.smoothTransition.zero_of_nonpos h).trans Real.smoothTransition.zero.symm)
    (fun _ h => (Real.smoothTransition.one_of_one_le h).trans Real.smoothTransition.one.symm) N

end Nonlinear
