module

import all Mathlib.Basic.Real.Basic
public import Chord.TiltStar
public import Chord.RatioVarianceLevel

@[expose] public section

open MeasureTheory Set

namespace Chord

theorem binCDF_eq_halfJ {n k : ℕ} (hk : k ≤ n) {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    let d := n+1
    let δ := (d : ℝ)*m-k
    let v := m*(1-m)
    binCDF d k m/binomialSlope n k m = (d : ℝ)*halfJ d (1-m) (1-δ) v ∧
      (1-binCDF d k m)/binomialSlope n k m = (d : ℝ)*halfJ d m δ v := by
  intro d δ v
  obtain ⟨hP,hN⟩ := binCDF_eq_tilt_J hk hm₀ hm₁
  change binCDF d k m/binomialSlope n k m =
    (∫ t in Ioi 0, (d : ℝ)*v*Real.exp ((1-m-δ)*t)/(1+v*AnalyticKernel.g m t)^(d+1)) at hP
  change (1-binCDF d k m)/binomialSlope n k m =
    (∫ t in Ioi 0, (d : ℝ)*v*Real.exp ((1-m-δ)*(-t))/(1+v*AnalyticKernel.g m (-t))^(d+1)) at hN
  constructor
  · rw [hP,halfJ,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [halfKernel_eq_g_pos,show 1-m+(1-δ)-1 = 1-m-δ by ring]
    ring
  · rw [hN,halfJ,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [halfKernel_eq_g_neg,show (1-m-δ)*(-t) = (m+δ-1)*t by ring]
    ring

theorem iid_star_at_most_half {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1) {b m L : ℝ} (hm : (∫ y, y ∂μ) = m)
    (hm₀ : 0 < m) (hm₁ : m < 1) (hb₀ : 0 ≤ b) (hb : b < (n+1 : ℕ)*m)
    (hp₀ : 0 < iidLowerTail (n+1) μ b) (hp₁ : iidLowerTail (n+1) μ b < 1)
    (hδ : (n+1 : ℕ)*m-b ≤ 1) (hδ₀ : (2-m)/3 ≤ (n+1 : ℕ)*m-b)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-m))
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    (hstar : binCDF (n+1) 0 (m-b/(n+1 : ℕ)) ≤ iidLowerTail (n+1) μ b) :
    iidLowerTail (n+1) μ b < 1/2 := by
  let d := n+1
  let δ := (d : ℝ)*m-b
  let a := δ/(d : ℝ)
  let p := iidLowerTail d μ b
  let v := ∫ y, (y-m)^2 ∂μ
  let w := a*(1-a)
  let P := binCDF d 0 a
  let S := max P (1/2)
  let z := S/(1-S)
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  have hd' : d ≠ 0 := by dsimp [d]; omega
  have ha₀ : 0 < a := div_pos (sub_pos.mpr hb) hd
  have ha : a ≤ m := (div_le_iff₀ hd).mpr (by dsimp [δ]; linarith only [hb₀])
  have ha₁ := ha.trans_lt hm₁
  have he : a = m-b/(d : ℝ) := by
    dsimp [a,δ]
    rw [sub_div,mul_div_cancel_left₀ _ hd.ne']
  have hmean : (d : ℝ)*a = δ := mul_div_cancel₀ _ hd.ne'
  have hstar' : P ≤ p := by simpa only [P,p,he] using hstar
  have hw : 0 < w := mul_pos ha₀ (sub_pos.mpr ha₁)
  have hwv : w < v := by
    by_contra! h
    have hh := iid_star_of_variance_le μ hμ hm hm₀ hm₁ hb₀ hb hp₀ hp₁ hδ hcontact hnBern
      (by simpa only [w,he] using h)
    exact hh.not_ge hstar
  have hS₀ : 1/2 ≤ S := le_max_right _ _
  have hS₁ : S < 1 := max_lt (hstar'.trans_lt hp₁) (by norm_num)
  have hz : 1 ≤ z := (one_le_div (sub_pos.mpr hS₁)).mpr (by linarith only [hS₀])
  have hL₀ : 0 < binomialSlope n 0 a := by
    simpa [binomialSlope] using pow_pos (sub_pos.mpr ha₁) n
  obtain ⟨hBpos,hBneg⟩ := binCDF_eq_halfJ (n := n) (Nat.zero_le n) ha₀ ha₁
  change P/binomialSlope n 0 a = (d : ℝ)*halfJ d (1-a) (1-((d : ℝ)*a-0)) w at hBpos
  change (1-P)/binomialSlope n 0 a = (d : ℝ)*halfJ d a ((d : ℝ)*a-0) w at hBneg
  rw [hmean,sub_zero] at hBpos hBneg
  have hbnd : halfJ d (1-a) (1-δ) w ≤ z*halfJ d a δ w := by
    have hP : P ≤ S := le_max_left _ _
    have hz' : z*(1-S) = S := div_mul_cancel₀ _ (sub_ne_zero.mpr hS₁.ne')
    have h := hP.trans (hz'.symm.trans_le
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hP 1) (zero_le_one.trans hz)))
    have hb := (div_le_div_of_nonneg_right h hL₀.le)
    rw [mul_div_assoc,hBpos,hBneg,← mul_left_comm] at hb
    exact (mul_le_mul_iff_of_pos_left hd).mp hb
  have hrate (r q : ℝ) (hr : 0 < r) (hq : q ≤ 1) : r+q-1 < ((d+1 : ℕ) : ℝ)*r := by
    have hh := mul_pos hd hr
    push_cast
    nlinarith only [hh,hq]
  have hq : 1-δ ≤ 1 := by dsimp [δ]; linarith only [hb]
  have hpw := halfJ_mono_kernel_variance hd' (sub_nonneg.mpr hm₁.le) (sub_le_sub_left ha 1)
    hq hw le_rfl (hrate _ _ (sub_pos.mpr hm₁) hq) (hrate _ _ (sub_pos.mpr ha₁) hq)
  have hnw := halfJ_mono_kernel_variance hd' ha₀.le ha hδ hw le_rfl
    (hrate _ _ ha₀ hδ) (hrate _ _ hm₀ hδ)
  have hA : halfJ d (1-m) (1-δ) w ≤ z*halfJ d m δ w :=
    hpw.trans (hbnd.trans (mul_le_mul_of_nonneg_left hnw (zero_le_one.trans hz)))
  have hcomp := J_ratio_le_level_of_lt_variance hm₀ hm₁ hδ₀ hw hwv hz
    (hrate _ _ (sub_pos.mpr hm₁) hq) (hrate _ _ hm₀ hδ) hA
  obtain ⟨hL,_⟩ := quota_slope_and_variance_pos μ hμ hm hb hp₀ hcontact
  obtain ⟨hP,hN⟩ := iid_tilt_J_strict μ hμ hm hm₀ hm₁ hb hp₀ hp₁ hcontact hnBern
  have hP' : p/L < (d : ℝ)*halfJ d (1-m) (1-δ) v := by
    unfold halfJ
    rw [← integral_const_mul]
    simpa only [halfKernel_eq_g_pos,show 1-m+(1-δ)-1 = 1-m-δ by ring,mul_div_assoc,mul_assoc] using hP
  have hN' : (d : ℝ)*halfJ d m δ v < (1-p)/L := by
    unfold halfJ
    rw [← integral_const_mul]
    simpa only [halfKernel_eq_g_neg,mul_div_assoc,mul_assoc] using hN hδ
  have hcomp' := mul_le_mul_of_nonneg_left hcomp hd.le
  rw [← mul_left_comm] at hcomp'
  have h := hP'.trans_le (hcomp'.trans (mul_le_mul_of_nonneg_left hN'.le (zero_le_one.trans hz)))
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hL] at h
  have hpS' : p < S := by
    change p < S/(1-S)*(1-p) at h
    rw [div_mul_eq_mul_div] at h
    have hh := (lt_div_iff₀ (sub_pos.mpr hS₁)).mp h
    nlinarith only [hh]
  exact (lt_max_iff.mp hpS').resolve_left (not_lt.mpr hstar')

end Chord
