module

public import Chord.RatioVarianceMonotone

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace Chord

theorem tendsto_halfKernelInverse_at_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (halfKernelInverse ha) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : 0 < halfKernel a ε := by
    have h := halfKernel_strictMonoOn a (mem_Ici.mpr (le_refl (0 : ℝ))) hε.le hε
    simpa [halfKernel] using h
  filter_upwards [Ioo_mem_nhdsGT hK] with t ht
  have hv := halfKernelInverse_spec ha ht.1
  have hv' : halfKernelInverse ha t < ε := by
    by_contra! h
    have h' := (halfKernel_strictMonoOn a).monotoneOn hε.le hv.1.le h
    rw [hv.2] at h'
    exact ht.2.not_ge h'
  simpa only [Real.dist_eq,sub_zero,abs_of_pos hv.1] using hv'

theorem tendsto_kernelDensity_ratio_at_zero {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (δ : ℝ) :
    Tendsto (fun t => kernelDensity (sub_pos.mpr hm₁) (1-δ) t/kernelDensity hm₀ δ t)
      (𝓝[>] 0) (𝓝 1) := by
  let S := facingDistance hm₀ hm₁
  let F (s : ℝ) := logSplitSkewAtZero m s+((2-m)/3-δ)*s
  have hS : Tendsto S (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun t => halfKernelInverse (sub_pos.mpr hm₁) t+halfKernelInverse hm₀ t) (𝓝[>] 0) (𝓝 0)
    simpa only [facingDistance,zero_add] using
      (tendsto_halfKernelInverse_at_zero (sub_pos.mpr hm₁)).add (tendsto_halfKernelInverse_at_zero hm₀)
  have hF : ContinuousAt F 0 := (hasDerivAt_logSplitSkewAtZero hm₀ hm₁).continuousAt.add
    (continuousAt_const.mul continuousAt_id)
  have hF₀ : F 0 = 0 := by simp [F,logSplitSkewAtZero]
  have hG : Tendsto (fun t => Real.exp (F (S t))) (𝓝[>] 0) (𝓝 1) := by
    have hh := Real.continuous_exp.continuousAt.tendsto.comp (hF.tendsto.comp hS)
    rw [hF₀, Real.exp_zero] at hh
    exact hh
  apply hG.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have ht₀ : 0 < S t := add_pos (halfKernelInverse_spec (sub_pos.mpr hm₁) ht).1
    (halfKernelInverse_spec hm₀ ht).1
  have he : F (S t) = Real.log (kernelDensity (sub_pos.mpr hm₁) (1-δ) t/kernelDensity hm₀ δ t) := by
    have h := kernelDensity_log_ratio hm₀ hm₁ (δ := δ) ht
    dsimp only [F]
    rw [logSplitSkewAtZero_eq hm₀ hm₁ ht₀.ne']
    exact h.symm
  rw [he,Real.exp_log]
  exact div_pos (kernelDensity_pos (sub_pos.mpr hm₁) (1-δ) ht) (kernelDensity_pos hm₀ δ ht)

theorem density_ratio_le_one_of_antitone {m δ t : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (ht : 0 < t)
    (h : AntitoneOn (fun x => kernelDensity (sub_pos.mpr hm₁) (1-δ) x/kernelDensity hm₀ δ x)
      (Ioi 0)) :
    kernelDensity (sub_pos.mpr hm₁) (1-δ) t/kernelDensity hm₀ δ t ≤ 1 :=
  le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_kernelDensity_ratio_at_zero hm₀ hm₁ δ)
    ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 t from Ioo_mem_nhdsGT ht).mono fun _ hu => h hu.1 ht hu.2.le)

theorem kernelDensity_ratio_antitone_of_large_deficit {m δ : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hδ : 1-m/2 ≤ δ) :
    AntitoneOn (fun t => kernelDensity (sub_pos.mpr hm₁) (1-δ) t/kernelDensity hm₀ δ t) (Ioi 0) := by
  rcases lt_or_ge m (1/2) with h | h
  · exact (kernelDensity_ratio_strictAnti_low_mean hm₀ h (by linarith)).antitoneOn
  · exact kernelDensity_ratio_antitone_high_mean h hm₁ (by linarith)

end Chord
