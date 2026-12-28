module

import Mathlib.Analysis.Convex.Deriv
public import Chord.RatioSkewSign

@[expose] public section

/-! Convexity or concavity of the log-density ratio as a function of the
distance between the facing kernel points. -/

open Filter Set
open scoped Topology

namespace Chord

theorem splitExponential_complement (m s : ℝ) :
    splitExponential m s = Real.exp s*splitExponential (1-m) (-s) := by
  unfold splitExponential
  rw [mul_add,mul_sub,← Real.exp_add,mul_left_comm (Real.exp s) (1-m),
    ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  rw [show s+(1-m)*(-s) = m*s by ring]
  ring

theorem logSplitSkew_complement {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) {s : ℝ} (hs : s ≠ 0) :
    logSplitSkew m s = -logSplitSkew (1-m) s := by
  have hm₀' : 0 < 1-m := sub_pos.mpr hm₁
  have hm₁' : 1-m < 1 := sub_lt_self 1 hm₀
  unfold logSplitSkew
  rw [splitExponential_complement m s,splitExponential_complement m (-s)]
  rw [Real.log_mul (Real.exp_pos _).ne' (splitExponential_pos hm₀' hm₁' (neg_ne_zero.mpr hs)).ne',
    Real.log_mul (Real.exp_pos _).ne' (splitExponential_pos hm₀' hm₁' (neg_ne_zero.mpr
      (neg_ne_zero.mpr hs))).ne', Real.log_exp,Real.log_exp,neg_neg]
  ring

theorem strictConvexOn_logSplitSkew {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1/2) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (logSplitSkew m) := by
  have hm₂ : m < 1 := hm₁.trans (by norm_num)
  apply strictConvexOn_of_deriv2_pos (convex_Ioi 0)
  · intro s hs
    exact (hasDerivAt_logSplitSkew hm₀ hm₂ (show 0 < s from hs).ne').continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    have hs' : 0 < s := hs
    have hEq : deriv (logSplitSkew m) =ᶠ[𝓝 s] logSplitSkewSlope m := by
      filter_upwards [Ioi_mem_nhds hs'] with t ht
      exact (hasDerivAt_logSplitSkew hm₀ hm₂ (show 0 < t from ht).ne').deriv
    change 0 < deriv (deriv (logSplitSkew m)) s
    rw [hEq.deriv_eq, (hasDerivAt_logSplitSkewSlope hm₀ hm₂ hs'.ne').deriv]
    exact (logSplitSkewCurvature_pos_iff hm₀ hm₂ hs'.ne').mpr (logSplitSkew_pos hm₀ hm₁ hs')

theorem strictConcaveOn_logSplitSkew {m : ℝ} (hm₀ : 1/2 < m) (hm₁ : m < 1) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (logSplitSkew m) := by
  have h := (strictConvexOn_logSplitSkew (sub_pos.mpr hm₁)
    (show 1-m < 1/2 by linarith)).neg
  exact h.congr (fun r hr => (logSplitSkew_complement (by linarith) hm₁
    (show 0 < r from hr).ne').symm)

end Chord
