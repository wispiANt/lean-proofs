module

public import Chord.FractionalQuotaVariance
public import Chord.IIDIntegerSlope

@[expose] public section

open MeasureTheory Set

namespace Chord

set_option maxHeartbeats 330000 in
theorem iid_fractional_quota_slope {n k : ℕ} (hk : k ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m b f L : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hb : b = k+f) (hf : f ∈ Icc (0 : ℝ) 1)
    (hδ : 1 ≤ (n+1 : ℕ)*m-b) (hfsmall : f*(1+1/(n+1 : ℕ)) ≤ 2*(b+1)/(n+1 : ℕ))
    (hp₀ : 0 < iidLowerTail (n+1) μ b) (hp₁ : iidLowerTail (n+1) μ b < 1)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-m))
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    (hmatch : binCDF (n+1) k (m-f/(n+1 : ℕ)) ≤ iidLowerTail (n+1) μ b) :
    L > binomialSlope n k (m-f/(n+1 : ℕ)) ∧ ((n+1 : ℕ)*m-b ≠ 1) := by
  let d := n+1
  let δ := (d : ℝ)*m-b
  let z := m-f/(d : ℝ)
  let v := ∫ y, (y-m)^2 ∂μ
  let w := z*(1-z)
  let p := iidLowerTail d μ b
  let B := binCDF d k z
  let T := binomialSlope n k z
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hd' : d ≠ 0 := Nat.ne_of_gt (Nat.cast_pos.mp hd)
  have hδ₀ : 0 < δ := zero_lt_one.trans_le hδ
  have hb' : b < (d : ℝ)*m := sub_pos.mp hδ₀
  obtain ⟨hL,hv⟩ := quota_slope_and_variance_pos μ hμ hm hb' hp₀ hcontact
  have hzw : z ≤ m := sub_le_self _ (div_nonneg hf.1 hd.le)
  have hz₁ := hzw.trans_lt hm₁
  have hzδ : (d : ℝ)*z-k = δ := by
    dsimp only [z,δ]
    rw [mul_sub,mul_div_cancel₀ _ hd.ne',hb]
    ring
  have hz₀ : 0 < z := by
    apply pos_of_mul_pos_right _ hd.le
    linarith only [hzδ,hδ₀,Nat.cast_nonneg (α := ℝ) k]
  have hvw : v ≤ w := iid_fractional_quota_variance_le hk μ hμ hm hm₀ hm₁ hb hf hδ hfsmall hcontact hmatch
  have hw := hv.trans_le hvw
  have hT : 0 < T := mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos hz₀ _))
    (pow_pos (sub_pos.mpr hz₁) _)
  have hrate (r : ℝ) (hr : 0 < r) : r+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*r := by
    have hh := mul_pos hd hr
    push_cast
    linarith only [hh,hδ₀]
  have hLE := halfJ_mono_kernel_variance hd' (sub_nonneg.mpr hm₁.le)
    (sub_le_sub_left hzw 1) (by linarith only [hδ₀] : 1-δ ≤ 1) hv hvw
    (hrate _ (sub_pos.mpr hm₁)) (hrate _ (sub_pos.mpr hz₁))
  obtain ⟨hE,hN⟩ := binCDF_eq_halfJ hk hz₀ hz₁
  change B/T = (d : ℝ)*halfJ d (1-z) (1-((d : ℝ)*z-k)) w at hE
  change (1-B)/T = (d : ℝ)*halfJ d z ((d : ℝ)*z-k) w at hN
  rw [hzδ] at hE hN
  have hstrict := iid_tilt_J_strict μ hμ hm hm₀ hm₁ hb' hp₀ hp₁ hcontact hnBern
  have hpos : p/L < (d : ℝ)*halfJ d (1-m) (1-δ) v := by
    rw [halfJ,← integral_const_mul]
    simpa only [halfKernel_eq_g_pos,show 1-m+(1-δ)-1 = 1-m-δ by ring,
      mul_div_assoc,mul_assoc] using hstrict.1
  refine ⟨?_,?_⟩
  · by_contra! hTL
    have hPT : p/T ≤ p/L := div_le_div_of_nonneg_left hp₀.le hL hTL
    have hbnd := hpos.trans_le ((mul_le_mul_of_nonneg_left hLE hd.le).trans_eq hE.symm)
    exact (hPT.trans_lt hbnd).not_ge (div_le_div_of_nonneg_right hmatch hT.le)
  · intro hδeq
    change δ = 1 at hδeq
    have hneg : (d : ℝ)*halfJ d m δ v < (1-p)/L := by
      rw [halfJ,← integral_const_mul]
      simpa only [halfKernel_eq_g_neg,mul_div_assoc,mul_assoc] using hstrict.2 hδeq.le
    have hNrate (r : ℝ) (hr : 0 < r) : r+δ-1 < ((d+1 : ℕ) : ℝ)*r := by
      have hh := mul_pos hd hr
      push_cast
      linarith only [hh,hδeq]
    have hmono := halfJ_mono_kernel_variance hd' hz₀.le hzw hδeq.le hw le_rfl
      (hNrate z hz₀) (hNrate m hm₀)
    have H := J_ratio_mono_of_density_ratio_antitone hm₀ hm₁
      (hrate _ (sub_pos.mpr hm₁)) (hNrate _ hm₀)
      (kernelDensity_ratio_antitone_of_large_deficit hm₀ hm₁ (by linarith only [hδeq,hm₀]))
    have hU := halfJ_mono_kernel_variance hd' (sub_nonneg.mpr hm₁.le) (sub_le_sub_left hzw 1)
      (by linarith only [hδ₀] : 1-δ ≤ 1) hw le_rfl
      (hrate _ (sub_pos.mpr hm₁)) (hrate _ (sub_pos.mpr hz₁))
    have hNpos := halfJ_pos hm₀.le hv (hNrate _ hm₀)
    have hNpos' := halfJ_pos hz₀.le hw (hNrate _ hz₀)
    have hR := (H hv hw hvw).trans
      ((div_le_div_of_nonneg_left
        (halfJ_pos (sub_nonneg.mpr hm₁.le) hw (hrate _ (sub_pos.mpr hm₁))).le
        hNpos' hmono).trans (div_le_div_of_nonneg_right hU hNpos'.le))
    have hB₁ : B < 1 := hmatch.trans_lt hp₁
    have hB₀ : 0 ≤ B := by unfold B binCDF; positivity
    have hratio : halfJ d (1-z) (1-δ) w/halfJ d z δ w = B/(1-B) := by
      have h := congrArg₂ (· / ·) hE hN
      rw [div_div_div_cancel_right₀ hT.ne',mul_div_mul_left _ _ hd.ne'] at h
      exact h.symm
    have hratio' := (div_le_iff₀ hNpos).mp (hR.trans_eq hratio)
    have hmix := mul_le_mul_of_nonneg_left hratio' hd.le
    rw [← mul_left_comm] at hmix
    have hh := hpos.trans_le (hmix.trans (mul_le_mul_of_nonneg_left hneg.le
      (div_nonneg hB₀ (sub_pos.mpr hB₁).le)))
    rw [← mul_div_assoc] at hh
    have hh' := (div_lt_div_iff_of_pos_right hL).mp hh
    rw [div_mul_eq_mul_div] at hh'
    have hfin := (lt_div_iff₀ (sub_pos.mpr hB₁)).mp hh'
    nlinarith only [hfin,hmatch]

end Chord
