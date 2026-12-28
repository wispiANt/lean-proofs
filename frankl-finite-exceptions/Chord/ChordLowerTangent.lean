module

public import Chord.ChordHazard

@[expose] public section

open Set

namespace Chord

theorem roundingUpper_lower_tangent {n k : ℕ} (hk : k < n)
    {u x : ℝ} (hu₀ : 0 < u) (hku : (k : ℝ) ≤ u) (hux : u ≤ x)
    (hxd : x < (n+1 : ℕ)) :
    let d := n+1
    let p := binCDF d k (u/d)
    roundingUpper n k p x / quotaSlope n k u + quotaExcessRatio n k p x ≥
      quotaVariance d x+(x-u)*x/d := by
  let d : ℝ := (n+1 : ℕ)
  let p := binCDF (n+1) k (u/d)
  let L := quotaSlope n k
  let H := roundingUpper n k p
  let T (t : ℝ) := quotaGap n k p t - (t/d)*L t
  let h := quotaExcessRatio n k p
  let E (t : ℝ) := H t/L u - quotaVariance (n+1) u + (u/d)*(t-u)
  have hL (t : ℝ) (ht : t ∈ Icc u x) : 0 < L t :=
    quotaSlope_pos hk.le (hu₀.trans_le ht.1) (ht.2.trans_lt hxd)
  have hLu : 0 < L u := hL u ⟨le_rfl,hux⟩
  have hT (t : ℝ) (ht : t ∈ Icc u x) : HasDerivAt T ((n-k : ℕ)*L t/(d-t)) t :=
    hasDerivAt_roundingUpper_slope hk.le p (hu₀.trans_le ht.1) (ht.2.trans_lt hxd)
  have hH (t : ℝ) (ht : t ∈ Icc u x) : HasDerivAt H (T t) t :=
    hasDerivAt_roundingUpper hk.le p (hu₀.trans_le ht.1) (ht.2.trans_lt hxd)
  have hhu : quotaGap n k p u = 0 := sub_self _
  have hTu : T u = -(u/d)*L u := by simp [T,hhu, neg_mul]
  have hE (t : ℝ) (ht : t ∈ Icc u x) : HasDerivAt E ((T t-T u)/L u) t := by
    have h₁ := ((hH t ht).div_const (L u)).sub_const (quotaVariance (n+1) u)
    have h₂ := ((hasDerivAt_id t).sub_const u).const_mul (u/d)
    have hd := h₁.add h₂
    convert hd using 1
    · rfl
    · rw [hTu]
      change (T t - -(u/d)*L u)/L u = T t/L u+(u/d)*1
      field_simp [hLu.ne']
      ring
  have hR (t : ℝ) (ht : t ∈ Icc u x) : HasDerivAt h
      (1-h t*((k : ℝ)/t - (n-k : ℕ)/(d-t))) t :=
    hasDerivAt_quotaExcessRatio hk.le p (hu₀.trans_le ht.1) (ht.2.trans_lt hxd)
  have hQ₀ (t : ℝ) (ht : t ∈ Icc u x) : 0 ≤ h t := by
    have hqi := quotaGap_difference_eq_integral hk.le p u t
    rw [hhu, sub_zero] at hqi
    have hn : 0 ≤ ∫ s in u..t, L s := by
      apply intervalIntegral.integral_nonneg ht.1
      intro r hr
      exact (hL r ⟨hr.1,hr.2.trans ht.2⟩).le
    exact div_nonneg (hqi ▸ hn) (hL t ht).le
  have hE₀ (t : ℝ) (ht : t ∈ Ioo u x) : 0 ≤ (T t-T u)/L u := by
    have hc : (Icc u t) ⊆ Icc u x := Icc_subset_Icc_right ht.2.le
    have hmono : MonotoneOn T (Icc u t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc u t)
        (fun s hs => (hT s (hc hs)).continuousAt.continuousWithinAt)
      · rw [interior_Icc]
        exact fun s hs => (hT s (hc (Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs' := hc (Ioo_subset_Icc_self hs)
        rw [(hT s hs').deriv]
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL s hs').le)
          (sub_nonneg.mpr (hs'.2.trans hxd.le))
    exact div_nonneg (sub_nonneg.mpr (hmono ⟨le_rfl,ht.1.le⟩ ⟨ht.1.le,le_rfl⟩ ht.1.le)) hLu.le
  have hE_before (t : ℝ) (ht : t ∈ Ioo u x) (htm : (n : ℝ)*t ≤ (k : ℝ)*d) :
      (t-u)/(d-u) ≤ (T t-T u)/L u := by
    have hc : Icc u t ⊆ Icc u x := Icc_subset_Icc_right ht.2.le
    obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope T
      (fun s => ((n-k : ℕ) : ℝ)*L s/(d-s)) ht.1
      (fun s hs => (hT s (hc hs)).continuousAt.continuousWithinAt)
      (fun s hs => hT s (hc (Ioo_subset_Icc_self hs)))
    have hn : (1 : ℝ) ≤ (n-k : ℕ) := by exact_mod_cast (show 1 ≤ n-k by omega)
    have hmono := quotaSlope_mono_before_mode hk.le hu₀ (ht.2.trans hxd) htm
    have hLo : L u ≤ L r := hmono ⟨le_rfl,ht.1.le⟩ ⟨hr.1.le,hr.2.le⟩ hr.1.le
    have hcomp : L u/(d-u) ≤ (n-k : ℕ)*L r/(d-r) := by
      have hden : 0 < d-r := sub_pos.mpr (hr.2.trans (ht.2.trans hxd))
      refine (div_le_div_of_nonneg_left hLu.le hden (sub_le_sub_left hr.1.le d)).trans ?_
      have hpos : 0 ≤ L r := (hL r (hc (Ioo_subset_Icc_self hr))).le
      have h := mul_le_mul_of_nonneg_right hn hpos
      rw [one_mul] at h
      exact div_le_div_of_nonneg_right (hLo.trans h) hden.le
    rw [he] at hcomp
    have hmul := mul_le_mul_of_nonneg_right hcomp (sub_nonneg.mpr ht.1.le)
    rw [div_mul_cancel₀ _ (sub_pos.mpr ht.1).ne'] at hmul
    apply (le_div_iff₀ hLu).mpr
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hm : MonotoneOn (fun t => E t+h t-t) (Icc u x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u x)
    · intro t ht
      exact (((hE t ht).add (hR t ht)).sub (hasDerivAt_id t)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht' := Ioo_subset_Icc_self ht
      exact (((hE t ht').add (hR t ht')).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' := Ioo_subset_Icc_self ht
      rw [show deriv (fun t => E t+h t-t) t =
        (T t-T u)/L u+(1-h t*((k : ℝ)/t - (n-k : ℕ)/(d-t)))-1 from
        (((hE t ht').add (hR t ht')).sub (hasDerivAt_id t)).deriv]
      have ht₀ := hu₀.trans ht.1
      have hdt := ht.2.trans hxd
      by_cases htmode : (n : ℝ)*t ≤ (k : ℝ)*d
      · have hell₀ : 0 ≤ (k : ℝ)/t - (n-k : ℕ)/(d-t) := by
          rw [quotaSlope_log_derivative hk.le ht₀ hdt]
          exact div_nonneg (sub_nonneg.mpr htmode) (mul_nonneg ht₀.le (sub_nonneg.mpr hdt.le))
        have hell₁ : (k : ℝ)/t - (n-k : ℕ)/(d-t) ≤ 1/(d-u) := by
          have hl := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k) hu₀ ht.1.le
          have hr := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (n-k))
            (sub_pos.mpr hdt) (sub_le_sub_left ht.1.le d)
          apply (sub_le_sub hl hr).trans
          have hdu : 0 < d-u := sub_pos.mpr (ht.1.trans hdt)
          rw [quotaSlope_log_derivative hk.le hu₀ (ht.1.trans hdt)]
          apply (div_le_div_iff₀ (mul_pos hu₀ hdu) hdu).mpr
          have he : (k : ℝ)*d - (n : ℝ)*u ≤ u := by
            have h := mul_le_mul_of_nonneg_right hku (show 0 ≤ d from Nat.cast_nonneg _)
            dsimp [d] at h ⊢
            push_cast at h ⊢
            nlinarith only [h]
          have hh := mul_le_mul_of_nonneg_right he hdu.le
          nlinarith only [hh]
        have hh : h t ≤ t-u := quotaExcessRatio_le_sub_before_mode hk.le hu₀ ht.1.le hdt htmode
        have hmul := mul_le_mul hh hell₁ hell₀ (sub_nonneg.mpr ht.1.le)
        rw [mul_one_div] at hmul
        have hcmp := hmul.trans (hE_before t ht htmode)
        linarith only [hcmp]
      · have hell : (k : ℝ)/t - (n-k : ℕ)/(d-t) ≤ 0 := by
          rw [quotaSlope_log_derivative hk.le ht₀ hdt]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge htmode))
            (mul_nonneg ht₀.le (sub_nonneg.mpr hdt.le))
        have hprod := mul_nonpos_of_nonneg_of_nonpos (hQ₀ t ht') hell
        linarith only [hprod,hE₀ t ht]
  have hMu := hm ⟨le_rfl,hux⟩ ⟨hux,le_rfl⟩ hux
  have hEzero : E u = 0 := by
    have he : H u = quotaVariance (n+1) u*L u := (roundingUpper_at_own_quantile u).1
    dsimp [E]
    rw [he, mul_div_cancel_right₀ _ hLu.ne', sub_self, sub_self, mul_zero, add_zero]
  have hRzero : h u = 0 := by dsimp [h,quotaExcessRatio]; rw [hhu,zero_div]
  change E u+h u-u ≤ E x+h x-x at hMu
  rw [hEzero,hRzero] at hMu
  change quotaVariance (n+1) x+(x-u)*x/d ≤ H x/L u+h x
  have he : quotaVariance (n+1) x+(x-u)*x/d =
      quotaVariance (n+1) u-(u/d)*(x-u)+(x-u) := by
    change x*(1-x/d)+(x-u)*x/d = u*(1-u/d)-(u/d)*(x-u)+(x-u)
    ring
  rw [he]
  dsimp [E] at hMu
  linarith only [hMu]

end Chord
