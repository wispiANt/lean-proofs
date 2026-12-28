module

public import Chord.RatioAtOrigin
public import Chord.RatioLogShape
public import Chord.RatioHalfJ
public import Mathlib.Analysis.Convex.Slope

@[expose] public section

/-! The high-mean monotonicity of the density ratio. Concavity and the
one-sided slope at zero give the sign along the positive half-line. -/

open Set Filter
open scoped Topology

namespace Chord

theorem antitoneOn_of_concave_deriv_at_zero_nonpos {F : ℝ → ℝ} {d : ℝ}
    (hF : ConcaveOn ℝ (Ioi (0 : ℝ)) F) (hd : HasDerivAt F d 0) (hd₀ : d ≤ 0) :
    AntitoneOn F (Ioi 0) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  by_contra! h
  let q := slope F s t
  have hq : 0 < q := by
    dsimp only [q]
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr h) (sub_pos.mpr hst)
  have hx (y : ℝ) (hy : y ∈ Ioo 0 s) : q ≤ slope F 0 y := by
    have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < y :=
      (eventually_lt_nhds hy.1).filter_mono nhdsWithin_le_nhds
    have h : ∀ᶠ x in 𝓝[>] (0 : ℝ), q ≤ slope F x y := by
      filter_upwards [hsmall,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hxy hx
      simpa only [q,slope_def_field] using
        (hF.slope_anti_adjacent hy.1 ht hy.2 hst).trans (hF.slope_anti_adjacent hx hs hxy hy.2)
    have hd₁ : ContinuousAt (fun x : ℝ => F y-F x) 0 :=
      continuousAt_const.sub hd.continuousAt
    have hd₂ : ContinuousAt (fun x : ℝ => y-x) 0 :=
      continuousAt_const.sub continuous_id.continuousAt
    have hlim : Tendsto (fun x : ℝ => slope F x y) (𝓝[>] (0 : ℝ)) (𝓝 (slope F 0 y)) := by
      simp_rw [slope_def_field]
      exact (hd₁.div hd₂ (by simpa only [sub_zero] using hy.1.ne')).tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim h
  have hy : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 s := Ioo_mem_nhdsGT hs
  have hl := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have he : q ≤ d := le_of_tendsto_of_tendsto tendsto_const_nhds hl (hy.mono hx)
  exact hq.not_ge (he.trans hd₀)

theorem kernelDensity_ratio_antitone_high_mean {m δ : ℝ}
    (hm₀ : 1/2 ≤ m) (hm₁ : m < 1) (hδ : (2-m)/3 ≤ δ) :
    AntitoneOn (fun t => kernelDensity (sub_pos.mpr hm₁) (1-δ) t/
      kernelDensity (show 0 < m by linarith) δ t) (Ioi 0) := by
  let hm : 0 < m := by linarith
  let S := facingDistance hm hm₁
  let F (s : ℝ) := logSplitSkewAtZero m s+((2-m)/3-δ)*s
  have hD : HasDerivAt F ((2-m)/3-δ) 0 := by
    have h := (hasDerivAt_logSplitSkewAtZero hm hm₁).add
      ((hasDerivAt_id (0 : ℝ)).const_mul ((2-m)/3-δ))
    change HasDerivAt (logSplitSkewAtZero m + fun y : ℝ => ((2-m)/3-δ)*id y) _ 0
    simpa only [zero_add, mul_one] using h
  have hLin : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun s => ((2-m)/3-δ)*s) := by
    refine ⟨convex_Ioi 0,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    ring_nf
    exact le_rfl
  have hF₀ : ConcaveOn ℝ (Ioi (0 : ℝ)) (logSplitSkewAtZero m) := by
    rcases hm₀.eq_or_lt with he | he
    · have hzero (r : ℝ) (hr : r ∈ Ioi 0) : logSplitSkewAtZero m r = 0 := by
        rw [logSplitSkewAtZero_eq hm hm₁ (show 0 < r from hr).ne']
        have hh := logSplitSkew_complement hm hm₁ (show 0 < r from hr).ne'
        rw [← he,show 1-(1/2 : ℝ) = 1/2 by norm_num] at hh
        rw [← he]
        linarith only [hh]
      exact (concaveOn_const (0 : ℝ) (convex_Ioi 0)).congr (fun r hr => (hzero r hr).symm)
    · exact (strictConcaveOn_logSplitSkew he hm₁).concaveOn.congr
        (fun r hr => (logSplitSkewAtZero_eq hm hm₁ (show 0 < r from hr).ne').symm)
  have hF : ConcaveOn ℝ (Ioi (0 : ℝ)) F := hF₀.add hLin
  have hmF := antitoneOn_of_concave_deriv_at_zero_nonpos hF hD (sub_nonpos.mpr hδ)
  intro x hx y hy hxy
  have hxₛ : 0 < S x := add_pos (halfKernelInverse_spec (sub_pos.mpr hm₁) hx).1
    (halfKernelInverse_spec hm hx).1
  have hyₛ : 0 < S y := add_pos (halfKernelInverse_spec (sub_pos.mpr hm₁) hy).1
    (halfKernelInverse_spec hm hy).1
  have he (t : ℝ) (ht : 0 < t) (htS : 0 < S t) :
      Real.log (kernelDensity (sub_pos.mpr hm₁) (1-δ) t/kernelDensity hm δ t) = F (S t) := by
    rw [show F (S t) = logSplitSkewAtZero m (S t)+((2-m)/3-δ)*S t from rfl,
      logSplitSkewAtZero_eq hm hm₁ htS.ne']
    exact kernelDensity_log_ratio hm hm₁ ht
  have hlog := hmF hxₛ hyₛ ((facingDistance_strictMonoOn hm hm₁).monotoneOn hx hy hxy)
  change F (S y) ≤ F (S x) at hlog
  rw [← he x hx hxₛ,← he y hy hyₛ] at hlog
  exact (Real.log_le_log_iff
    (div_pos (kernelDensity_pos (sub_pos.mpr hm₁) (1-δ) hy) (kernelDensity_pos hm δ hy))
    (div_pos (kernelDensity_pos (sub_pos.mpr hm₁) (1-δ) hx) (kernelDensity_pos hm δ hx))).mp hlog

end Chord
