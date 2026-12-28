module

public import Chord.RatioAtDeficitOne
public import Chord.RatioJEndpoint
public import Chord.TiltBinomial

@[expose] public section

open Filter MeasureTheory Set

namespace Chord

theorem halfJ_lt_at_unit_deficit {d : ℕ} (hd : 0 < d) {m v : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hv : 0 < v) :
    halfJ d (1-m) 0 v < halfJ d m 1 v := by
  let F (t : ℝ) := kernelDensity (sub_pos.mpr hm₁) 0 t/(1+v*t)^(d+1)
  let G (t : ℝ) := kernelDensity hm₀ 1 t/(1+v*t)^(d+1)
  have hD : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h₀ : (1-m)+0-1 < ((d+1 : ℕ) : ℝ)*(1-m) := by
    have h : 0 < (d : ℝ)*(1-m) := mul_pos hD (sub_pos.mpr hm₁)
    push_cast
    nlinarith only [h]
  have h₁ : m+1-1 < ((d+1 : ℕ) : ℝ)*m := by
    have h : 0 < (d : ℝ)*m := mul_pos hD hm₀
    push_cast
    nlinarith only [h]
  have hF : IntegrableOn F (Ioi 0) := by
    simpa only [F,ratioWeight,one_div,one_mul,div_eq_mul_inv,mul_comm] using
      kernelDensity_weight_integrable (sub_pos.mpr hm₁) hv h₀
  have hG : IntegrableOn G (Ioi 0) := by
    simpa only [G,ratioWeight,one_div,one_mul,div_eq_mul_inv,mul_comm] using
      kernelDensity_weight_integrable hm₀ hv h₁
  have hpos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < G t-F t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply sub_pos.mpr
    exact div_lt_div_of_pos_right (kernelDensity_lt_at_deficit_one hm₀ hm₁ ht)
      (by have ht' : 0 < t := ht; positivity)
  have hnon := hpos.mono fun _ h => h.le
  have hgap : 0 < ∫ t in Ioi (0 : ℝ), G t-F t := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hnon)
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnon (hG.sub hF)).mp he.symm
    have hh := (hpos.and hz).mono (fun _ h => h.1.ne' h.2)
    have hbot : volume.restrict (Ioi (0 : ℝ)) = 0 :=
      by simpa only [eventually_false_iff_eq_bot,ae_eq_bot] using hh
    have h := congrArg (fun P : Measure ℝ => P univ) hbot
    simp [Measure.restrict_apply] at h
  rw [integral_sub hG hF] at hgap
  rw [halfJ_change (sub_pos.mpr hm₁),halfJ_change hm₀]
  exact mul_lt_mul_of_pos_left (sub_pos.mp hgap) hv

theorem binCDF_at_integer_mean_gt_half {n k : ℕ} (hk₀ : 0 < k) (hk : k ≤ n) :
    1/2 < binCDF (n+1) k ((k : ℝ)/(n+1 : ℕ)) := by
  let d := n+1
  let m := (k : ℝ)/(d : ℝ)
  let v := m*(1-m)
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  have hm₀ : 0 < m := div_pos (Nat.cast_pos.mpr hk₀) hd
  have hm₁ : m < 1 := (div_lt_one hd).mpr (Nat.cast_lt.mpr (by omega))
  have hv : 0 < v := mul_pos hm₀ (sub_pos.mpr hm₁)
  have hm : (d : ℝ)*m = k := by dsimp only [m]; field_simp
  have h := halfJ_lt_at_unit_deficit (d := d) (by omega) (sub_pos.mpr hm₁)
    (sub_lt_self _ hm₀) hv
  have h' : halfJ d m 0 v < halfJ d (1-m) 1 v := by
    simpa only [sub_sub_cancel] using h
  have hL : 0 < binomialSlope n k m :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos hm₀ _))
      (pow_pos (sub_pos.mpr hm₁) _)
  obtain ⟨hP,hN⟩ := binCDF_eq_tilt_J hk hm₀ hm₁
  change binCDF d k m/binomialSlope n k m =
    (∫ s in Ioi (0 : ℝ), (d : ℝ)*v*Real.exp ((1-m-((d : ℝ)*m-k))*s) /
      (1+v*AnalyticKernel.g m s)^(d+1)) at hP
  change (1-binCDF d k m)/binomialSlope n k m =
    (∫ s in Ioi (0 : ℝ), (d : ℝ)*v*Real.exp ((1-m-((d : ℝ)*m-k))*(-s)) /
      (1+v*AnalyticKernel.g m (-s))^(d+1)) at hN
  rw [hm,sub_self,sub_zero] at hP hN
  have heP : binCDF d k m / binomialSlope n k m = (d : ℝ)*halfJ d (1-m) 1 v := by
    rw [hP,halfJ,← integral_const_mul]
    simp only [halfKernel_eq_g_pos,add_sub_cancel_right, mul_div_assoc,mul_assoc]
  have heN : (1-binCDF d k m)/binomialSlope n k m = (d : ℝ)*halfJ d m 0 v := by
    rw [hN,halfJ,← integral_const_mul]
    simp only [halfKernel_eq_g_neg,add_zero,mul_div_assoc,mul_assoc]
    congr 4
    ring
  have H := mul_lt_mul_of_pos_left h' hd
  rw [← heP,← heN] at H
  have H := (div_lt_div_iff_of_pos_right hL).mp H
  change 1/2 < binCDF d k m
  linarith only [H]

theorem binCDF_at_integer_mean_lt_half {n k : ℕ} (hk₀ : 0 < k) (hk : k ≤ n) :
    binCDF (n+1) (k-1) ((k : ℝ)/(n+1 : ℕ)) < 1/2 := by
  let d := n+1
  let m := (k : ℝ)/(d : ℝ)
  let v := m*(1-m)
  let j := k-1
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  have hm₀ : 0 < m := div_pos (Nat.cast_pos.mpr hk₀) hd
  have hm₁ : m < 1 := (div_lt_one hd).mpr (Nat.cast_lt.mpr (by omega))
  have hv : 0 < v := mul_pos hm₀ (sub_pos.mpr hm₁)
  have hm : (d : ℝ)*m-(j : ℝ) = 1 := by
    have h : (d : ℝ)*m = k := by dsimp only [m]; field_simp
    rw [h,show (j : ℝ) = (k : ℝ)-1 by dsimp only [j]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]]
    ring
  have h := halfJ_lt_at_unit_deficit (d := d) (by omega) hm₀ hm₁ hv
  have hj : j ≤ n := by dsimp [j]; omega
  have hL : 0 < binomialSlope n j m :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) (pow_pos hm₀ _))
      (pow_pos (sub_pos.mpr hm₁) _)
  obtain ⟨hP,hN⟩ := binCDF_eq_tilt_J hj hm₀ hm₁
  change binCDF d j m/binomialSlope n j m =
    (∫ s in Ioi (0 : ℝ), (d : ℝ)*v*Real.exp ((1-m-((d : ℝ)*m-j))*s) /
      (1+v*AnalyticKernel.g m s)^(d+1)) at hP
  change (1-binCDF d j m)/binomialSlope n j m =
    (∫ s in Ioi (0 : ℝ), (d : ℝ)*v*Real.exp ((1-m-((d : ℝ)*m-j))*(-s)) /
      (1+v*AnalyticKernel.g m (-s))^(d+1)) at hN
  rw [hm] at hP hN
  have heP : binCDF d j m / binomialSlope n j m = (d : ℝ)*halfJ d (1-m) 0 v := by
    rw [hP,halfJ,← integral_const_mul]
    simp only [halfKernel_eq_g_pos,add_zero, mul_div_assoc,mul_assoc]
  have heN : (1-binCDF d j m)/binomialSlope n j m = (d : ℝ)*halfJ d m 1 v := by
    rw [hN,halfJ,← integral_const_mul]
    simp only [halfKernel_eq_g_neg,add_sub_cancel_right,mul_div_assoc,mul_assoc]
    congr 4
    ring
  have H := mul_lt_mul_of_pos_left h hd
  rw [← heP,← heN] at H
  have H := (div_lt_div_iff_of_pos_right hL).mp H
  change binCDF d j m < 1/2
  linarith only [H]

end Chord
