module

import all Mathlib.Basic.Real.Basic
public import Chord.TiltJMonotone
public import Chord.TiltLemma
public import Chord.TiltBinomial

@[expose] public section

open MeasureTheory Set

namespace Chord

theorem iid_star_of_variance_le {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1) {b m L : ℝ} (hm : (∫ y, y ∂μ) = m)
    (hm₀ : 0 < m) (hm₁ : m < 1) (hb₀ : 0 ≤ b) (hb : b < (n+1 : ℕ)*m)
    (hp₀ : 0 < iidLowerTail (n+1) μ b) (hp₁ : iidLowerTail (n+1) μ b < 1)
    (hδ : (n+1 : ℕ)*m-b ≤ 1)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-m))
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    (hvar : (∫ y, (y-m)^2 ∂μ) ≤
      (m-b/(n+1 : ℕ))*(1-(m-b/(n+1 : ℕ)))) :
    iidLowerTail (n+1) μ b < binCDF (n+1) 0 (m-b/(n+1 : ℕ)) := by
  let d := n+1
  let δ := (d : ℝ)*m-b
  let a := δ/(d : ℝ)
  let p := iidLowerTail d μ b
  let P := binCDF d 0 a
  let v := ∫ y, (y-m)^2 ∂μ
  let w := a*(1-a)
  let L₀ := binomialSlope n 0 a
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  have hδ₀ : 0 < δ := sub_pos.mpr hb
  have ha₀ : 0 < a := div_pos hδ₀ hd
  have ha : a ≤ m := (div_le_iff₀ hd).mpr (by dsimp [δ]; linarith)
  have ha₁ : a < 1 := ha.trans_lt hm₁
  have haeq : a = m-b/(d : ℝ) := by
    dsimp [a,δ]
    rw [sub_div,mul_div_cancel_left₀ _ hd.ne']
  have hwa : v ≤ w := by simpa only [w,haeq] using hvar
  obtain ⟨hL,hv⟩ := quota_slope_and_variance_pos μ hμ hm hb hp₀ hcontact
  have hw : 0 < w := mul_pos ha₀ (sub_pos.mpr ha₁)
  have hrate (r : ℝ) (hr : 0 < r) : r+δ-1 < ((d+1 : ℕ) : ℝ)*r := by
    have h := mul_pos hd hr
    push_cast
    linarith only [show δ ≤ 1 from hδ,h]
  have hL₀ : 0 < L₀ := by
    have h : 0 < 1-a := sub_pos.mpr ha₁
    simpa [L₀,binomialSlope] using pow_pos h n
  have hP : P = (1-a)*L₀ := by
    simp [P,L₀,binCDF,binomialSlope,d,pow_succ',mul_comm]
  have hP₀ : 0 < P := hP.symm ▸ mul_pos (sub_pos.mpr ha₁) hL₀
  have hP₁ : P < 1 := by
    have h := binCDF_strictAntiOn (show 0 < d by dsimp [d]; omega)
      (show 0 ∈ Icc (0 : ℝ) 1 by norm_num) ⟨ha₀.le,ha₁.le⟩ ha₀
    simpa only [P,binCDF_at_zero] using h
  have hmean : (d : ℝ)*a = δ := by
    dsimp only [a]
    field_simp
  have hB := (binCDF_eq_tilt_J (n := n) (k := 0) (Nat.zero_le n) ha₀ ha₁).2
  change (1-P)/L₀ = (∫ t in Ioi 0, (d : ℝ)*w*Real.exp ((1-a-((d : ℝ)*a-0))*(-t)) /
    (1+w*AnalyticKernel.g a (-t))^(d+1)) at hB
  have hB' : (1-P)/L₀ = (d : ℝ)*halfJ d a δ w := by
    rw [hB,halfJ,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [halfKernel_eq_g_neg, hmean, sub_zero, show (1-a-δ)*(-t) = (a+δ-1)*t by ring]
    simp only [mul_div_assoc,mul_assoc]
  have hmu := halfJ_mono_kernel_variance (d := d) (by dsimp [d]; omega)
    ha₀.le ha hδ hw (le_refl w) (hrate a ha₀) (hrate m hm₀)
  have hVmono := halfJ_div_antitone_variance (d := d) hm₀.le hv hwa (hrate m hm₀)
  have hcomp : halfJ d a δ w/w ≤ halfJ d m δ v/v :=
    (div_le_div_of_nonneg_right hmu hw.le).trans hVmono
  have hJ := (iid_tilt_J_strict μ hμ hm hm₀ hm₁ hb hp₀ hp₁ hcontact hnBern).2 hδ
  change (∫ t in Ioi 0, (d : ℝ)*v*Real.exp ((m+δ-1)*t)/
    (1+v*AnalyticKernel.g m (-t))^(d+1)) < (1-p)/L at hJ
  have hJ' : (d : ℝ)*halfJ d m δ v < (1-p)/L := by
    unfold halfJ
    rw [← integral_const_mul]
    simpa only [halfKernel_eq_g_neg,mul_div_assoc,mul_assoc] using hJ
  have hR : p*δ ≤ L*((d : ℝ)*v) := quota_centered_moment_lb μ hμ hm hcontact
  have hR' : (halfJ d a δ w/w)*p*δ < (1-p) := by
    have hpos : 0 ≤ halfJ d a δ w/w := by
      have h := div_nonneg (show 0 ≤ 1-P by linarith only [hP₁]) hL₀.le
      rw [hB'] at h
      exact div_nonneg (nonneg_of_mul_nonneg_right h hd) hw.le
    have h₁ := mul_le_mul_of_nonneg_left hR hpos
    have h₂ := (le_div_iff₀ hv).mp hcomp
    have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hL.le hd.le)
    have h₄ := (lt_div_iff₀ hL).mp hJ'
    nlinarith only [h₁,h₃,h₄]
  have hw' : (d : ℝ)*w = δ*(1-a) := by
    dsimp [w]
    rw [← mul_assoc,hmean]
  have hnorm : (halfJ d a δ w/w)*δ*P = 1-P := by
    have he := (div_eq_iff hL₀.ne').mp hB'
    have he' : δ*P = ((d : ℝ)*w)*L₀ := by rw [hw',hP]; ring
    rw [mul_assoc,he']
    field_simp
    nlinarith only [he]
  have hfinal := mul_lt_mul_of_pos_right hR' hP₀
  have hleft : (halfJ d a δ w/w*p*δ)*P = p*(1-P) := by
    rw [← hnorm]
    ring
  rw [hleft] at hfinal
  rw [← haeq]
  nlinarith only [hfinal]

end Chord
