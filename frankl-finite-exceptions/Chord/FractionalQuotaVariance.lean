module

public import Chord.RoundingVariance
public import Chord.ChordHazard

@[expose] public section

/-! Beyond the mode, the rounding comparison bounds the variance by
the variance at the same deficit and the integer part of the quota. -/

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ProbabilityTheory

namespace Chord

theorem quotaSlope_antitone_after_mode {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 0 < a) (hb : b < (n+1 : ℕ)) (hm : (k : ℝ)*(n+1 : ℕ) ≤ (n : ℝ)*a) :
    AntitoneOn (quotaSlope n k) (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (quotaSlope_continuous n k).continuousOn
  · rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_quotaSlope (ha.trans hx.1) (hx.2.trans hb)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx₀ := ha.trans hx.1
    have hx₁ := hx.2.trans hb
    rw [(hasDerivAt_quotaSlope (n := n) (k := k) hx₀ hx₁).deriv,quotaSlope_log_derivative hk hx₀ hx₁]
    have h := mul_le_mul_of_nonneg_left hx.1.le (Nat.cast_nonneg (α := ℝ) n)
    exact mul_nonpos_of_nonneg_of_nonpos (quotaSlope_pos hk hx₀ hx₁).le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm.trans h))
        (mul_nonneg hx₀.le (sub_nonneg.mpr hx₁.le)))

theorem quotaGap_ge_interval_mul_slope {n k : ℕ} (hk : k ≤ n) {z x : ℝ}
    (hz : 0 < z) (hx : x < (n+1 : ℕ)) (hzx : z ≤ x)
    (hmode : (k : ℝ)*(n+1 : ℕ) ≤ (n : ℝ)*z) :
    (x-z)*quotaSlope n k x ≤ binCDF (n+1) k (z/(n+1 : ℕ))-binCDF (n+1) k (x/(n+1 : ℕ)) := by
  let p := binCDF (n+1) k (z/(n+1 : ℕ))
  have hmono := quotaSlope_antitone_after_mode hk hz hx hmode
  have h := intervalIntegral.integral_mono_on (μ := volume) hzx
    (continuous_const.intervalIntegrable z x) ((quotaSlope_continuous n k).intervalIntegrable z x)
    (fun t ht => hmono ht ⟨hzx,le_rfl⟩ ht.2)
  rw [intervalIntegral.integral_const,smul_eq_mul,quotaGap_difference_eq_integral hk p] at h
  simpa only [quotaGap,p,sub_self,sub_zero] using h

theorem iid_fractional_quota_variance_le {n k : ℕ} (hk : k ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m b f L : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hb : b = k+f) (hf : f ∈ Icc (0 : ℝ) 1)
    (hδ : 1 ≤ (n+1 : ℕ)*m-b) (hfsmall : f*(1+1/(n+1 : ℕ)) ≤ 2*(b+1)/(n+1 : ℕ))
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-m))
    (hmatch : binCDF (n+1) k (m-f/(n+1 : ℕ)) ≤ iidLowerTail (n+1) μ b) :
    (∫ y, (y-m)^2 ∂μ) ≤ (m-f/(n+1 : ℕ))*(1-(m-f/(n+1 : ℕ))) := by
  let d := n+1
  let x := (d : ℝ)*m
  let z := x-f
  let q := m-f/(d : ℝ)
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hx : x < (d : ℝ) := by dsimp [x]; nlinarith only [hm₁,hd,mul_pos hd (sub_pos.mpr hm₁)]
  have hz : 0 < z := by dsimp [z,x]; linarith only [hδ,hb,Nat.cast_nonneg (α := ℝ) k]
  have hzx : z ≤ x := sub_le_self _ hf.1
  have hmode : (k : ℝ)*(d : ℝ) ≤ (n : ℝ)*z := by
    have he : (k : ℝ)+1 ≤ z := by dsimp [z,x]; linarith only [hδ,hb]
    have hN := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
    push_cast [d] at ⊢
    nlinarith only [hN,hkn]
  have hxq : x/(d : ℝ) = m := mul_div_cancel_left₀ _ hd.ne'
  have hzq : z/(d : ℝ) = q := by dsimp [z,q]; rw [sub_div,hxq]
  have hG := quotaGap_ge_interval_mul_slope hk hz hx hzx hmode
  change (x-z)*binomialSlope n k (x/(d : ℝ)) ≤
    binCDF d k (z/(d : ℝ))-binCDF d k (x/(d : ℝ)) at hG
  rw [hxq,hzq,show x-z = f by dsimp [z]; ring] at hG
  let M : I := ⟨m,hm₀.le,hm₁.le⟩
  have hV := iid_rounding_variance_bound (m := M) μ hμ hm hm₀ hm₁ hk hb hcontact
  have hBC := lowerTail_binomial (d := d) (k := k) (by dsimp [d]; omega) M
    (b := (k : ℝ)) le_rfl (lt_add_one _)
  change (d : ℝ)*(∫ y, (y-m)^2 ∂μ) ≤ (d : ℝ)*(m*(1-m)) -
    (1-f)*(iidLowerTail d μ b-(Bin(ℝ,d,M)).real (Iic (k : ℝ)))/binomialSlope n k m at hV
  rw [hBC] at hV
  have hL : 0 < binomialSlope n k m := by
    have h := quotaSlope_pos hk (hz.trans_le hzx) hx
    change 0 < binomialSlope n k (x/(d : ℝ)) at h
    rwa [hxq] at h
  have hQ : f ≤ (iidLowerTail d μ b-binCDF d k m)/binomialSlope n k m :=
    (le_div_iff₀ hL).mpr (hG.trans (sub_le_sub_right hmatch _))
  rw [mul_div_assoc] at hV
  have hV' := hV.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hQ (sub_nonneg.mpr hf.2)) _)
  apply (mul_le_mul_iff_of_pos_left hd).mp
  apply hV'.trans
  have hs : f*(1+1/(d : ℝ)) ≤ 2*m := by
    have h := mul_le_mul_of_nonneg_left (show b+1 ≤ x by dsimp [x]; linarith only [hδ])
      (show (0 : ℝ) ≤ 2 by norm_num)
    have h' := (div_le_div_of_nonneg_right h hd.le)
    have hx' : 2*x/(d : ℝ) = 2*m := by dsimp [x]; rw [mul_div_assoc,mul_div_cancel_left₀ _ hd.ne']
    exact hfsmall.trans (hx' ▸ h')
  have he : (d : ℝ)*(q*(1-q)) - ((d : ℝ)*(m*(1-m))-(1-f)*f) =
      f*(2*m-f*(1+1/(d : ℝ))) := by
    dsimp [q]
    field_simp [hd.ne']
    ring
  exact sub_nonneg.mp (he ▸ mul_nonneg hf.1 (sub_nonneg.mpr hs))

end Chord
