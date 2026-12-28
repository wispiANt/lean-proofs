module

public import Chord.RatioAntitoneOrigin

@[expose] public section

/-! A second proof of the low-mean density-ratio comparison uses convexity
in the facing distance and boundedness at infinity. -/

open Set Filter
open scoped Topology

namespace Chord

private theorem strictAntiOn_of_strictConvexOn_eventually_le {F : ℝ → ℝ}
    (hF : StrictConvexOn ℝ (Ioi (0 : ℝ)) F) {M : ℝ}
    (hM : ∀ᶠ z in atTop, F z ≤ M) : StrictAntiOn F (Ioi 0) := by
  intro x hx y _ hxy
  by_contra! h
  have hn : 0 ≤ slope F x y := by
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hxy.le)
  let z := y+1
  have hyz : y < z := lt_add_one y
  have hz : z ∈ Ioi 0 := (show 0 < x from hx).trans (hxy.trans hyz)
  let q := slope F y z
  have hq : 0 < q := hn.trans_lt (by
    simpa only [q,slope_def_field] using hF.slope_strict_mono_adjacent hx hz hxy hyz)
  have he : ∀ᶠ u : ℝ in atTop, max (z+1) (z+(M-F z)/q+1) ≤ u :=
    eventually_ge_atTop _
  obtain ⟨u,hu,hu'⟩ := (he.and hM).exists
  have hzu : z < u := by linarith only [le_trans (le_max_left _ _) hu]
  have huu : u ∈ Ioi 0 := (show 0 < z from hz).trans hzu
  have hq' : q ≤ slope F z u := by
    simpa only [q,slope_def_field] using (hF.slope_strict_mono_adjacent
      ((show 0 < x from hx).trans hxy) huu hyz hzu).le
  rw [slope_def_field] at hq'
  have hh := (le_div_iff₀ (sub_pos.mpr hzu)).mp hq'
  have hg : (M-F z)/q < u-z := by linarith only [le_trans (le_max_right _ _) hu]
  have hk := (div_lt_iff₀ hq).mp hg
  linarith only [hh,hk,hu']

theorem kernelDensity_ratio_strictAnti_low_mean {m δ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1/2) (hδ : 1-m ≤ δ) :
    StrictAntiOn (fun t => kernelDensity (show 0 < 1-m by linarith) (1-δ) t/
      kernelDensity hm₀ δ t) (Ioi 0) := by
  have hm₂ : m < 1 := by linarith
  let S := facingDistance hm₀ hm₂
  let F (s : ℝ) := logSplitSkew m s+((2-m)/3-δ)*s
  have hLin : ConvexOn ℝ (Ioi (0 : ℝ)) (fun s => ((2-m)/3-δ)*s) := by
    refine ⟨convex_Ioi 0,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    ring_nf
    exact le_rfl
  have hF : StrictConvexOn ℝ (Ioi (0 : ℝ)) F :=
    (strictConvexOn_logSplitSkew hm₀ hm₁).add_convexOn hLin
  have hlim : Tendsto (fun s : ℝ => Real.exp (-(m*s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos hm₀).mpr tendsto_id)
  have hb : 0 < (1-m)/2 := by linarith
  have hM : ∀ᶠ s in atTop, F s ≤ -Real.log ((1-m)/2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually (Iio_mem_nhds hb)] with s hs he
    have hs₀ : 0 < s := by linarith
    have hM := splitExponential_pos hm₀ hm₂ hs₀.ne'
    have hN := splitExponential_pos hm₀ hm₂ (neg_ne_zero.mpr hs₀.ne')
    have hM' : splitExponential m s ≤ Real.exp s := by
      have h₁ : 1 ≤ Real.exp s := Real.one_le_exp (le_of_lt hs₀)
      have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hm₂.le)
      have h₃ := Real.exp_pos (m*s)
      unfold splitExponential
      nlinarith only [h₂,h₃]
    have hN' : (1-m)/2 ≤ splitExponential m (-s) := by
      change Real.exp (-(m*s)) < (1-m)/2 at he
      unfold splitExponential
      rw [mul_neg]
      linarith only [he,mul_nonneg hm₀.le (Real.exp_pos (-s)).le]
    have h₁ := Real.log_le_log hM hM'
    rw [Real.log_exp] at h₁
    have h₂ := Real.log_le_log hb hN'
    have h₃ := mul_nonneg (show 0 ≤ δ+m-1 by linarith) hs₀.le
    dsimp only [F,logSplitSkew]
    nlinarith only [h₁,h₂,h₃]
  have hFA := strictAntiOn_of_strictConvexOn_eventually_le hF hM
  intro x hx y hy hxy
  have hxₛ : 0 < S x := add_pos (halfKernelInverse_spec (sub_pos.mpr hm₂) hx).1
    (halfKernelInverse_spec hm₀ hx).1
  have hyₛ : 0 < S y := add_pos (halfKernelInverse_spec (sub_pos.mpr hm₂) hy).1
    (halfKernelInverse_spec hm₀ hy).1
  have hh := hFA hxₛ hyₛ (facingDistance_strictMonoOn hm₀ hm₂ hx hy hxy)
  change F (S y) < F (S x) at hh
  dsimp only [F,S] at hh
  rw [← kernelDensity_log_ratio hm₀ hm₂ (δ := δ) (show 0 < x from hx),
    ← kernelDensity_log_ratio hm₀ hm₂ (δ := δ) (show 0 < y from hy)] at hh
  exact (Real.log_lt_log_iff
    (div_pos (kernelDensity_pos (sub_pos.mpr hm₂) (1-δ) hy) (kernelDensity_pos hm₀ δ hy))
    (div_pos (kernelDensity_pos (sub_pos.mpr hm₂) (1-δ) hx) (kernelDensity_pos hm₀ δ hx))).mp hh

end Chord
