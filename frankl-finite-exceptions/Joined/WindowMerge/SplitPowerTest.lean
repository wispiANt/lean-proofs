module

import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

open Filter Set
open scoped Topology

namespace WindowMerge

attribute [local instance 10000] IsModuleTopology.toContinuousSMul

private theorem split_power_slope_deriv (p : ℝ) (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * |y|^(p-2)) ((p-1)*|x|^(p-2)) x := by
  have aux (x : ℝ) (hx : x ≠ 0) :
      HasDerivAt (fun y : ℝ => y * |y|^(p-2)) ((p-1)*|x|^(p-2)) x := by
    have hpow (t : ℝ) (ht : 0 < t) :
        HasDerivAt (fun y : ℝ => y*y^(p-2)) ((p-1)*t^(p-2)) t := by
      have hd := (hasDerivAt_id t).fun_mul
        (Real.hasDerivAt_rpow_const (p := p-2) (Or.inl ht.ne'))
      refine hd.congr_deriv ?_
      change 1*t^(p-2) + t*((p-2)*t^(p-2-1)) = _
      have he := Real.rpow_sub_one (x := t) (y := p-2) ht.ne'
      rw [he]
      field_simp
      ring
    rcases hx.lt_or_gt with hx | hx
    · have h := ((hpow (-x) (neg_pos.mpr hx)).comp x (hasDerivAt_neg x)).neg
      simp only [mul_neg_one, neg_neg] at h
      rw [abs_of_neg hx]
      apply h.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [abs_of_neg hy]
    · rw [abs_of_pos hx]
      apply (hpow x hx).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [abs_of_pos hy]
  rcases eq_or_ne x 0 with rfl | hx
  · apply hasDerivAt_of_hasDerivAt_of_ne aux
    · exact (continuous_id.mul ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp continuous_abs)).continuousAt
    · exact (continuous_const.mul ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp continuous_abs)).continuousAt
  · exact aux x hx

/-- The power tests used in the continuous split identity have both
derivatives at every point, including at the centering point. -/
theorem split_centered_power_derivatives (p m z : ℝ) (hp : 2 ≤ p) :
    HasDerivAt (fun y : ℝ => |y-m|^p) (p*(z-m)*|z-m|^(p-2)) z ∧
    HasDerivAt (fun y : ℝ => p*(y-m)*|y-m|^(p-2))
      (p*(p-1)*|z-m|^(p-2)) z := by
  have hshift := (hasDerivAt_id z).sub_const m
  have h₁ (x : ℝ) : HasDerivAt (fun y : ℝ => |y|^p) (p*x*|x|^(p-2)) x := by
    have hpos (x : ℝ) (hx : 0 < x) :
        HasDerivAt (fun y : ℝ => |y|^p) (p*x*x^(p-2)) x := by
      have h := Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')
      have he : x^(p-1) = x*x^(p-2) := by
        rw [show p-1 = 1+(p-2) by ring, Real.rpow_add hx, Real.rpow_one]
      rw [he, ← mul_assoc] at h
      apply h.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [abs_of_pos hy]
    have aux (x : ℝ) (hx : x ≠ 0) :
        HasDerivAt (fun y : ℝ => |y|^p) (p*x*|x|^(p-2)) x := by
      rcases hx.lt_or_gt with hx | hx
      · have h := (hpos (-x) (neg_pos.mpr hx)).comp x (hasDerivAt_neg x)
        simpa only [Function.comp_def, abs_neg, abs_of_neg hx, mul_neg, mul_neg_one, neg_mul,
          neg_neg, mul_one] using h
      · simpa only [abs_of_pos hx] using hpos x hx
    rcases eq_or_ne x 0 with rfl | hx
    · apply hasDerivAt_of_hasDerivAt_of_ne aux
      · exact ((Real.continuous_rpow_const (by linarith)).comp continuous_abs).continuousAt
      · exact ((continuous_const.mul continuous_id).mul
          ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp continuous_abs)).continuousAt
    · exact aux x hx
  constructor
  · simpa only [Function.comp_def, id_eq, mul_one] using (h₁ (z-m)).comp z hshift
  · simpa only [Function.comp_def, id_eq, mul_one, mul_assoc] using
      (((split_power_slope_deriv p hp (z-m)).const_mul p).comp z hshift)

end WindowMerge
