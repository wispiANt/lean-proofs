module

import all Mathlib.Basic.Real.Basic
public import Chord.RankSmallDeficit
public import Chord.TiltStarHalf

@[expose] public section

open MeasureTheory Set

namespace Chord

theorem J_ratio_endpoint {d : ℕ} {m δ a b c : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hδ : (2-m)/3 ≤ δ)
    (hp : 1-m+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*(1-m))
    (hn : m+δ-1 < ((d+1 : ℕ) : ℝ)*m) :
    halfJ d (1-m) (1-δ) b/halfJ d m δ b ≤
      max (halfJ d (1-m) (1-δ) a/halfJ d m δ a)
        (halfJ d (1-m) (1-δ) c/halfJ d m δ c) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_max_left _ _
  rcases hbc.eq_or_lt with rfl | hbc
  · exact le_max_right _ _
  rcases lt_or_ge m (1/2) with h | h
  · exact J_ratio_endpoint_low_mean hm₀ h ha hab hbc hp hn
  exact ((J_ratio_mono_of_density_ratio_antitone hm₀ hm₁ hp hn
    (kernelDensity_ratio_antitone_high_mean h hm₁ hδ)) (ha.trans hab : 0 < b)
    ((ha.trans hab).trans hbc : 0 < c) hbc.le).trans (le_max_right _ _)

set_option maxHeartbeats 160000 in
theorem iid_star_active_rank_slope_lt {n k : ℕ} (hk : k ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {b m L : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hkb : (k : ℝ) ≤ b) (hb : b < (n+1 : ℕ)*m)
    (hp₀ : 0 < iidLowerTail (n+1) μ b) (hp₁ : iidLowerTail (n+1) μ b < 1)
    (hδ : (n+1 : ℕ)*m-b ≤ 1)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-m))
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    (hactive : binCDF (n+1) 0 (m-b/(n+1 : ℕ)) ≤
      binCDF (n+1) k (((k : ℝ)+((n+1 : ℕ)*m-b))/(n+1 : ℕ)))
    (hprob : binCDF (n+1) k (((k : ℝ)+((n+1 : ℕ)*m-b))/(n+1 : ℕ)) ≤ iidLowerTail (n+1) μ b) :
    L < binomialSlope n k (((k : ℝ)+((n+1 : ℕ)*m-b))/(n+1 : ℕ)) := by
  let d := n+1
  let δ := (d : ℝ)*m-b
  let a := δ/(d : ℝ)
  let q := ((k : ℝ)+δ)/(d : ℝ)
  let p := iidLowerTail d μ b
  let Q := binCDF d k q
  let P := binCDF d 0 a
  let v := ∫ y, (y-m)^2 ∂μ
  let w := a*(1-a)
  let u := q*(1-q)
  let T := binomialSlope n k q
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  have hd' : d ≠ 0 := Nat.ne_of_gt (Nat.cast_pos.mp hd)
  have hδ₀ : 0 < δ := sub_pos.mpr hb
  have hb₀ : 0 ≤ b := (Nat.cast_nonneg k).trans hkb
  have ha₀ : 0 < a := div_pos hδ₀ hd
  have ha : a ≤ q := (div_le_div_iff_of_pos_right hd).mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hq : q ≤ m := (div_le_iff₀ hd).mpr (by dsimp [δ]; linarith only [hkb])
  have hq₀ := ha₀.trans_le ha
  have hq₁ := hq.trans_lt hm₁
  have ha₁ := ha.trans_lt hq₁
  have hw : 0 < w := mul_pos ha₀ (sub_pos.mpr ha₁)
  have hu : 0 < u := mul_pos hq₀ (sub_pos.mpr hq₁)
  have haeq : a = m-b/(d : ℝ) := by
    dsimp only [a,δ]
    rw [sub_div,mul_div_cancel_left₀ _ hd.ne']
  have hactive' : P ≤ Q := by simpa only [P,haeq] using hactive
  have hbound : Q ≤ p := hprob
  have hvw : w < v := by
    by_contra! hvw
    have hstrict := iid_star_of_variance_le μ hμ hm hm₀ hm₁ hb₀ hb hp₀ hp₁ hδ hcontact hnBern
      (by simpa only [w,haeq] using hvw)
    exact hstrict.not_ge (by simpa only [P,haeq] using hactive'.trans hbound)
  have hv := hw.trans hvw
  have hL : 0 < L := (quota_slope_and_variance_pos μ hμ hm hb hp₀ hcontact).1
  have hT : 0 < T :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos hq₀ _))
      (pow_pos (sub_pos.mpr hq₁) _)
  have hrate (r : ℝ) (hr : 0 < r) : r+δ-1 < ((d+1 : ℕ) : ℝ)*r := by
    have h := mul_pos hd hr
    push_cast
    linarith only [hδ,h]
  have hplus (r : ℝ) (hr : 0 < r) : r+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*r := by
    have h := mul_pos hd hr
    push_cast
    linarith only [hδ₀,h]
  have hqδ : (d : ℝ)*q-k = δ := by dsimp only [q]; rw [mul_div_cancel₀ _ hd.ne',add_sub_cancel_left]
  have haδ : (d : ℝ)*a-0 = δ := by dsimp only [a]; rw [mul_div_cancel₀ _ hd.ne',sub_zero]
  obtain ⟨hQplus,hQminus⟩ := binCDF_eq_halfJ hk hq₀ hq₁
  obtain ⟨hPplus,hPminus⟩ := binCDF_eq_halfJ (n := n) (Nat.zero_le n) ha₀ ha₁
  change Q/T = (d : ℝ)*halfJ d (1-q) (1-((d : ℝ)*q-k)) u at hQplus
  change (1-Q)/T = (d : ℝ)*halfJ d q ((d : ℝ)*q-k) u at hQminus
  change P/binomialSlope n 0 a = (d : ℝ)*halfJ d (1-a) (1-((d : ℝ)*a-0)) w at hPplus
  change (1-P)/binomialSlope n 0 a = (d : ℝ)*halfJ d a ((d : ℝ)*a-0) w at hPminus
  rw [hqδ] at hQplus hQminus
  rw [haδ] at hPplus hPminus
  have hJ := iid_tilt_J_strict μ hμ hm hm₀ hm₁ hb hp₀ hp₁ hcontact hnBern
  have hJpos : p/L < (d : ℝ)*halfJ d (1-m) (1-δ) v := by
    rw [halfJ,← integral_const_mul]
    simpa only [halfKernel_eq_g_pos,show 1-m+(1-δ)-1 = 1-m-δ by ring,
      mul_div_assoc,mul_assoc] using hJ.1
  have hJneg : (d : ℝ)*halfJ d m δ v < (1-p)/L := by
    rw [halfJ,← integral_const_mul]
    simpa only [halfKernel_eq_g_neg,mul_assoc,mul_div_assoc] using hJ.2 hδ
  by_contra! hTL
  have hvu : v < u := by
    by_contra! h
    have hmon := halfJ_mono_kernel_variance hd' hq₀.le hq hδ hu h (hrate q hq₀) (hrate m hm₀)
    have hh : (1-p)/L ≤ (1-Q)/T :=
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hp₁.le) hT hTL).trans
        (div_le_div_of_nonneg_right (sub_le_sub_left hbound 1) hT.le)
    have hc := mul_le_mul_of_nonneg_left hmon hd.le
    rw [← hQminus] at hc
    exact (hJneg.trans_le hh).not_ge hc
  have hk₀ : 0 < k := by
    by_contra! h
    have hn : k = 0 := by omega
    have he : q = a := by simp [q, a, hn]
    exact (hvw.trans hvu).ne (congrArg (fun r : ℝ => r*(1-r)) he.symm)
  have hδ' : 2/3 < δ := by
    by_contra! h
    exact (binCDF_rank_small_deficit hk₀ hk hδ₀ h).not_ge hactive'
  have hP₁ : P < 1 := (hactive'.trans hbound).trans_lt hp₁
  have hQ₁ : Q < 1 := hbound.trans_lt hp₁
  have hP₀ : 0 ≤ P := by simp [P,binCDF]; positivity
  have hQ₀ : 0 ≤ Q := hP₀.trans hactive'
  let R (r : ℝ) := halfJ d (1-m) (1-δ) r/halfJ d m δ r
  have hR (r z : ℝ) (hr : 0 < r) (hz₀ : 0 < z) (hz₁ : z < 1) (hz : z ≤ m) :
      R r ≤ halfJ d (1-z) (1-δ) r/halfJ d z δ r := by
    change halfJ d (1-m) (1-δ) r/halfJ d m δ r ≤ _
    have hh := halfJ_mono_kernel_variance hd' (sub_nonneg.mpr hm₁.le)
      (sub_le_sub_left hz 1) (by linarith only [hδ₀] : 1-δ ≤ 1) hr le_rfl
      (hplus _ (sub_pos.mpr hm₁)) (hplus _ (sub_pos.mpr hz₁))
    have hg := halfJ_mono_kernel_variance hd' hz₀.le hz hδ hr le_rfl (hrate _ hz₀) (hrate _ hm₀)
    have hden := halfJ_pos hz₀.le hr (hrate _ hz₀)
    exact (div_le_div_of_nonneg_left
      (halfJ_pos (sub_nonneg.mpr hm₁.le) hr (hplus _ (sub_pos.mpr hm₁))).le
      hden hg).trans (div_le_div_of_nonneg_right hh hden.le)
  have hZ (r z B D : ℝ) (hD : 0 < D)
      (hBplus : B/D = (d : ℝ)*halfJ d (1-z) (1-δ) r)
      (hBminus : (1-B)/D = (d : ℝ)*halfJ d z δ r) :
      halfJ d (1-z) (1-δ) r/halfJ d z δ r = B/(1-B) := by
    have h := congrArg₂ (· / ·) hBplus hBminus
    rw [div_div_div_cancel_right₀, mul_div_mul_left _ _ hd.ne'] at h
    · exact h.symm
    · exact hD.ne'
  have hD₀ : 0 < binomialSlope n 0 a := by
    simpa [binomialSlope] using pow_pos (sub_pos.mpr ha₁) n
  have hRw := (hR w a hw ha₀ ha₁ (ha.trans hq)).trans_eq (hZ w a P _ hD₀ hPplus hPminus)
  have hRu := (hR u q hu hq₀ hq₁ hq).trans_eq (hZ u q Q T hT hQplus hQminus)
  have hcmp := J_ratio_endpoint hm₀ hm₁ hw hvw.le hvu.le
    (by linarith only [hδ',hm₀]) (hplus _ (sub_pos.mpr hm₁)) (hrate _ hm₀)
  have ho : ∀ {z : ℝ}, 0 ≤ z → z ≤ p → z < 1 → z/(1-z) ≤ p/(1-p) := by
    intro z hz hz' hz₁
    have hzPos := sub_pos.mpr hp₁
    exact (div_le_div_of_nonneg_left hz hzPos (sub_le_sub_left hz' 1)).trans
      (div_le_div_of_nonneg_right hz' hzPos.le)
  have hbnd : R v ≤ p/(1-p) := hcmp.trans
    (max_le (hRw.trans (ho hP₀ (hactive'.trans hbound) hP₁)) (hRu.trans (ho hQ₀ hbound hQ₁)))
  have hN := halfJ_pos hm₀.le hv (hrate _ hm₀)
  have hcm := mul_le_mul_of_nonneg_left ((div_le_iff₀ hN).mp hbnd) hd.le
  rw [← mul_left_comm] at hcm
  have hcontr := hJpos.trans_le (hcm.trans (mul_le_mul_of_nonneg_left hJneg.le
    (div_nonneg hp₀.le (sub_nonneg.mpr hp₁.le))))
  have he : p/(1-p)*((1-p)/L) = p/L := by
    rw [div_mul_div_comm, mul_comm (1-p) L, mul_div_mul_right _ _ (sub_pos.mpr hp₁).ne']
  rw [he] at hcontr
  exact (lt_irrefl _) hcontr

end Chord
