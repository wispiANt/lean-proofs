module

public import Chord.RatioDensityOrigin

@[expose] public section

/-! At levels at least one the low-mean density ratio has only an upward
crossing. The variance comparison at those levels does not need an
integral asymptotic at infinite variance. -/

open Filter Set MeasureTheory
open scoped Topology

namespace Chord

private theorem kernelDensity_ratio_upper_region_low {m δ L : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1/2) (hL : 1 ≤ L) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y)
    (h : L < kernelDensity (show 0 < 1-m by linarith) (1-δ) x/kernelDensity hm₀ δ x) :
    L < kernelDensity (show 0 < 1-m by linarith) (1-δ) y/kernelDensity hm₀ δ y := by
  have hm₂ : m < 1 := by linarith
  let S := facingDistance hm₀ hm₂
  let F (s : ℝ) := logSplitSkewAtZero m s+((2-m)/3-δ)*s
  let r (t : ℝ) := kernelDensity (sub_pos.mpr hm₂) (1-δ) t/kernelDensity hm₀ δ t
  have hcont : ContinuousAt F 0 :=
    (hasDerivAt_logSplitSkewAtZero hm₀ hm₂).continuousAt.add
      (continuousAt_const.mul continuousAt_id)
  have hzero : F 0 = 0 := by simp [F,logSplitSkewAtZero]
  have hlin : ConvexOn ℝ (Ioi (0 : ℝ)) (fun s => ((2-m)/3-δ)*s) := by
    refine ⟨convex_Ioi 0,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    ring_nf
    exact le_rfl
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) F :=
    ((strictConvexOn_logSplitSkew hm₀ hm₁).convexOn.congr
      (fun z hz => (logSplitSkewAtZero_eq hm₀ hm₂ (show 0 < z from hz).ne').symm)).add hlin
  rcases hxy.eq_or_lt with rfl | hxy
  · exact h
  have hy := hx.trans hxy
  have hS (t : ℝ) (ht : 0 < t) : 0 < S t :=
    add_pos (halfKernelInverse_spec (sub_pos.mpr hm₂) ht).1 (halfKernelInverse_spec hm₀ ht).1
  have hR (t : ℝ) (ht : 0 < t) : 0 < r t :=
    div_pos (kernelDensity_pos (sub_pos.mpr hm₂) (1-δ) ht) (kernelDensity_pos hm₀ δ ht)
  have he (t : ℝ) (ht : 0 < t) : Real.log (r t) = F (S t) := by
    dsimp only [F]
    rw [logSplitSkewAtZero_eq hm₀ hm₂ (hS t ht).ne']
    exact kernelDensity_log_ratio hm₀ hm₂ ht
  have hL₀ := zero_lt_one.trans_le hL
  have hlogs : Real.log L < F (S x) := by
    rw [← he x hx]
    exact (Real.log_lt_log_iff hL₀ (hR x hx)).mpr h
  have hFpos : 0 < F (S x) := (Real.log_nonneg hL).trans_lt hlogs
  have hN : ∀ᶠ e in 𝓝[>] (0 : ℝ), F e < F (S x) :=
    ((hcont.tendsto.eventually (Iio_mem_nhds (by simpa only [hzero] using hFpos))).filter_mono
      nhdsWithin_le_nhds)
  obtain ⟨e,heI,heF⟩ := ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioo 0 (S x) from
      Ioo_mem_nhdsGT (hS x hx)).and hN).exists
  have hxy' := facingDistance_strictMonoOn hm₀ hm₂ hx hy hxy
  have hh := hconv.slope_mono_adjacent heI.1 (hS y hy) heI.2 hxy'
  have hl' := (div_pos (sub_pos.mpr heF) (sub_pos.mpr heI.2)).trans_le hh
  change S x < S y at hxy'
  change 0 < (F (S y)-F (S x))/(S y-S x) at hl'
  have hF := sub_pos.mp (by
    have h' := (lt_div_iff₀ (sub_pos.mpr hxy')).mp hl'
    simpa only [zero_mul] using h')
  have hf := hlogs.trans hF
  rw [← he y hy] at hf
  exact (Real.log_lt_log_iff hL₀ (hR y hy)).mp hf

theorem J_ratio_le_level_of_lt_variance {d : ℕ} {m δ a b L : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hδ : (2-m)/3 ≤ δ) (ha : 0 < a) (hab : a < b)
    (hL : 1 ≤ L)
    (hp : 1-m+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*(1-m))
    (hn : m+δ-1 < ((d+1 : ℕ) : ℝ)*m)
    (hA : halfJ d (1-m) (1-δ) a ≤ L*halfJ d m δ a) :
    halfJ d (1-m) (1-δ) b ≤ L*halfJ d m δ b := by
  let F (t : ℝ) := kernelDensity (sub_pos.mpr hm₁) (1-δ) t
  let H (t : ℝ) := kernelDensity hm₀ δ t
  let q (t : ℝ) := L*H t-F t
  have hIF (v : ℝ) (hv : 0 < v) : IntegrableOn (fun t => ratioWeight d v t*F t) (Ioi 0) :=
    kernelDensity_weight_integrable (sub_pos.mpr hm₁) hv hp
  have hIH (v : ℝ) (hv : 0 < v) : IntegrableOn (fun t => ratioWeight d v t*H t) (Ioi 0) :=
    kernelDensity_weight_integrable hm₀ hv hn
  have hQ (v t : ℝ) : ratioWeight d v t*q t = L*(ratioWeight d v t*H t)-ratioWeight d v t*F t := by
    dsimp [q]
    ring
  have hI (v : ℝ) (hv : 0 < v) : IntegrableOn (fun t => ratioWeight d v t*q t) (Ioi 0) := by
    simp_rw [hQ]
    exact ((hIH v hv).const_mul L).sub (hIF v hv)
  have he (v : ℝ) (hv : 0 < v) :
      v*(∫ t in Ioi 0, ratioWeight d v t*q t) =
        L*halfJ d m δ v-halfJ d (1-m) (1-δ) v := by
    simp_rw [hQ]
    rw [integral_sub ((hIH v hv).const_mul L) (hIF v hv),integral_const_mul,
      halfJ_eq_weighted_density (sub_pos.mpr hm₁),halfJ_eq_weighted_density hm₀]
    change v*(L*(∫ t in Ioi 0, ratioWeight d v t*H t)-(∫ t in Ioi 0, ratioWeight d v t*F t)) =
      L*(v*(∫ t in Ioi 0, ratioWeight d v t*H t))-v*(∫ t in Ioi 0, ratioWeight d v t*F t)
    ring
  have hsign {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hq : q s < 0) : q t < 0 := by
    have Hs : 0 < H s := kernelDensity_pos hm₀ δ hs
    have Ht : 0 < H t := kernelDensity_pos hm₀ δ (hs.trans_le hst)
    have hs' : L < F s/H s := (lt_div_iff₀ Hs).mpr (sub_neg.mp hq)
    rcases lt_or_ge m (1/2) with hm | hm
    · exact sub_neg.mpr ((lt_div_iff₀ Ht).mp (kernelDensity_ratio_upper_region_low hm₀ hm hL hs hst hs'))
    · have hb : F s/H s ≤ 1 := density_ratio_le_one_of_antitone hm₀ hm₁ hs
        (kernelDensity_ratio_antitone_high_mean hm hm₁ hδ)
      exact False.elim (hs'.not_ge (hb.trans hL))
  have hA' : 0 ≤ ∫ t in Ioi 0, ratioWeight d a t*q t := by
    apply nonneg_of_mul_nonneg_right _ ha
    rw [he a ha]
    exact sub_nonneg.mpr hA
  have hb := ha.trans hab
  have h := integral_weighted_nonneg_of_upper_negative ha.le hab q
    (fun {_ _} => hsign) (hI a ha) (hI b hb) hA'
  have hh := mul_nonneg hb.le h
  rw [he b hb] at hh
  exact sub_nonneg.mp hh

end Chord
