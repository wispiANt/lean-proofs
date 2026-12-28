module

public import Chord.RatioHalfJ
public import Chord.RatioLogShape

@[expose] public section

/-! The matched density ratio as a convex function of the distance
between the two equal-kernel endpoints. -/

open Set

namespace Chord

noncomputable def matchedDensityRatio (m δ S : ℝ) : ℝ :=
  Real.exp (logSplitSkew m S+((2-m)/3-δ)*S)

theorem matchedDensityRatio_convex {m : ℝ} (hm : 0 < m) (hm₁ : m < 1/2) (δ : ℝ) :
    ConvexOn ℝ (Ioi 0) (matchedDensityRatio m δ) := by
  have h := (strictConvexOn_logSplitSkew hm hm₁).convexOn
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  let c := (2-m)/3-δ
  have h₀ := h.2 hx hy ha hb hab
  change logSplitSkew m (a*x+b*y) ≤ a*logSplitSkew m x+b*logSplitSkew m y at h₀
  have h₁ : logSplitSkew m (a*x+b*y)+c*(a*x+b*y) ≤
      a*(logSplitSkew m x+c*x)+b*(logSplitSkew m y+c*y) := by nlinarith only [h₀]
  change Real.exp (logSplitSkew m (a*x+b*y)+c*(a*x+b*y)) ≤
    a*Real.exp (logSplitSkew m x+c*x)+b*Real.exp (logSplitSkew m y+c*y)
  exact (Real.exp_le_exp.mpr h₁).trans
    (convexOn_exp.2 (mem_univ (logSplitSkew m x+c*x))
      (mem_univ (logSplitSkew m y+c*y)) ha hb hab)

theorem matchedDensityRatio_eq {m δ t : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (ht : 0 < t) :
    matchedDensityRatio m δ (facingDistance hm₀ hm₁ t) =
      kernelDensity (sub_pos.mpr hm₁) (1-δ) t/kernelDensity hm₀ δ t := by
  have h := kernelDensity_log_ratio (δ := δ) hm₀ hm₁ ht
  have hpos := div_pos (kernelDensity_pos (sub_pos.mpr hm₁) (1-δ) ht)
    (kernelDensity_pos hm₀ δ ht)
  unfold matchedDensityRatio
  rw [← h, Real.exp_log hpos]

end Chord
