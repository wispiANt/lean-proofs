module

public import Chord.RatioAtOrigin
public import Chord.RatioJEndpoint
public import Chord.RatioSkewSign

@[expose] public section

/-! At deficits at or below (2−m)/3, the common density ratio
is strictly increasing for m < 1/2. -/

open Set Filter
open scoped Topology

namespace Chord

theorem kernelDensity_ratio_strictMono_low_deficit {m δ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1/2) (hδ : δ ≤ (2-m)/3) :
    StrictMonoOn (fun t => kernelDensity (show 0 < 1-m by linarith only [hm₁]) (1-δ) t/
      kernelDensity hm₀ δ t) (Ioi 0) := by
  have hm₂ : m < 1 := hm₁.trans (by norm_num)
  let c := (2-m)/3-δ
  let S := facingDistance hm₀ hm₂
  let F (s : ℝ) := logSplitSkewAtZero m s+c*s
  have hC : ContinuousAt F 0 := (hasDerivAt_logSplitSkewAtZero hm₀ hm₂).continuousAt.add (by fun_prop)
  have h0 : F 0 = 0 := by simp [F,logSplitSkewAtZero_zero]
  have hPos (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : 0 < F s := by
    change 0 < logSplitSkewAtZero m s+c*s
    rw [logSplitSkewAtZero_eq hm₀ hm₂ (mem_Ioi.mp hs).ne']
    exact add_pos_of_pos_of_nonneg (logSplitSkew_pos hm₀ hm₁ (mem_Ioi.mp hs))
      (mul_nonneg (sub_nonneg.mpr hδ) hs.le)
  have hConvex : StrictConvexOn ℝ (Ioi 0) F := by
    have hBase := (strictConvexOn_logSplitSkew hm₀ hm₁).congr
      (fun z hz => (logSplitSkewAtZero_eq hm₀ hm₂ (mem_Ioi.mp hz).ne').symm)
    have hLin : ConvexOn ℝ (Ioi 0) (fun z : ℝ => c*z) := by
      refine ⟨convex_Ioi _,?_⟩
      intro x hx y hy a b ha hb hab
      simp only [smul_eq_mul]
      exact le_of_eq (by ring)
    exact hBase.add_convexOn hLin
  have hF : StrictMonoOn F (Ioi 0) := by
    intro x hx y hy hxy
    have hlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hh : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := hC.continuousWithinAt
      rwa [h0] at hh
    have hl := hlim (Iio_mem_nhds (hPos x hx))
    have hxsmall : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < x :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)
    have hxpos : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioi 0 := self_mem_nhdsWithin
    obtain ⟨z,⟨hz₁,hz₂⟩,hz₃⟩ := ((hxpos.and hxsmall).and hl).exists
    have h := hConvex.slope_strict_mono_adjacent hz₁ hy hz₂ hxy
    have hzF : F z < F x := hz₃
    have hSlope : 0 < (F x-F z)/(x-z) := div_pos (sub_pos.mpr hzF) (sub_pos.mpr hz₂)
    exact sub_pos.mp ((div_pos_iff.mp (hSlope.trans h)).elim And.left
      (fun hNeg => ((sub_pos.mpr hxy).not_gt hNeg.2).elim))
  have hSpos (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : S t ∈ Ioi 0 :=
    add_pos (halfKernelInverse_spec (sub_pos.mpr hm₂) ht).1 (halfKernelInverse_spec hm₀ ht).1
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      Real.log (kernelDensity (sub_pos.mpr hm₂) (1-δ) t/kernelDensity hm₀ δ t) = F (S t) := by
    change _ = logSplitSkewAtZero m (S t)+c*S t
    have hs : S t ≠ 0 := (hSpos t ht).ne'
    rw [logSplitSkewAtZero_eq hm₀ hm₂ hs]
    exact kernelDensity_log_ratio hm₀ hm₂ ht
  intro x hx y hy hxy
  rw [← Real.log_lt_log_iff (div_pos (kernelDensity_pos _ _ hx) (kernelDensity_pos hm₀ δ hx))
    (div_pos (kernelDensity_pos _ _ hy) (kernelDensity_pos hm₀ δ hy)),he x hx,he y hy]
  exact hF (hSpos x hx) (hSpos y hy) (facingDistance_strictMonoOn hm₀ hm₂ hx hy hxy)

end Chord
