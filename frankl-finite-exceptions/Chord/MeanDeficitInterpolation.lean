module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Endpoints and the middle Bernstein coefficient control the
remaining quadratic in the mean-slope certificate. -/

open Set

namespace Chord.AnalyticKernel

theorem quadratic_nonneg_of_bernstein_bounds {a b c t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hleft : 0 ≤ a) (hmiddle : 0 ≤ a+b/2) (hright : 0 ≤ a+b+c) :
    0 ≤ a+b*t+c*t^2 := by
  have he : a+b*t+c*t^2 = (1-t)^2*a+2*t*(1-t)*(a+b/2)+t^2*(a+b+c) := by ring
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hleft)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)) hmiddle))
    (mul_nonneg (sq_nonneg _) hright)

theorem nonneg_of_concave_interval_endpoints {F : ℝ → ℝ} {l r x : ℝ}
    (hF : ConcaveOn ℝ (Icc l r) F) (hx : x ∈ Icc l r) (hl : 0 ≤ F l) (hr : 0 ≤ F r) :
    0 ≤ F x := by
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | h
  · rwa [le_antisymm hx.2 hx.1]
  let t := (x-l)/(r-l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr h.le)
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hx.2 _)
  have ht'' : t*(r-l) = x-l := by unfold t; exact div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  have he : (1-t)*l+t*r = x := by linarith only [ht'']
  have hb := hF.2 (show l ∈ Icc l r from ⟨le_rfl,h.le⟩)
    (show r ∈ Icc l r from ⟨h.le,le_rfl⟩) (sub_nonneg.mpr ht') ht (by ring : 1-t+t = 1)
  simp only [smul_eq_mul,he] at hb
  exact (add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hl) (mul_nonneg ht hr)).trans hb

end Chord.AnalyticKernel
