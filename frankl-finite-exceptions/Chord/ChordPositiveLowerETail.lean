module

public import Chord.ChordCompactECUse
public import Chord.ChordKernelRatioBounds
public import Chord.CompactTailRationalBounds

@[expose] public section

open Set

namespace Chord.AnalyticKernel

theorem positive_tail_g_ge_hundred {m a : ℝ} (hm : m ≤ 1/2) (ha : 12 ≤ a) :
    100 ≤ g m a := by
  have hcont : Continuous (integrand m) := by unfold integrand; fun_prop
  have hnonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ integrand m t :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht))
  have hexp : (50 : ℝ) ≤ Real.exp 4 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num) 9
    norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
    linarith only [h]
  have hlarge (t : ℝ) (ht : 8 ≤ t) : 25 ≤ integrand m t := by
    have h₁ : (50 : ℝ) ≤ Real.exp ((1-m)*t) :=
      hexp.trans (Real.exp_le_exp.mpr (by
        have h := mul_le_mul (show (1/2 : ℝ) ≤ 1-m by linarith only [hm]) ht
          (by norm_num) (by linarith only [hm])
        norm_num at h
        exact h))
    have h₂ : (1/2 : ℝ) ≤ 1-Real.exp (-t) := by
      have h := (Real.exp_le_exp.mpr (show -t ≤ -1 by linarith only [ht])).trans exp_neg_one_le_three_eighths
      linarith only [h]
    unfold integrand
    rw [show Real.exp (-m*t)*(Real.exp t-1) =
        Real.exp ((1-m)*t)*(1-Real.exp (-t)) by
      rw [mul_sub,mul_sub,mul_one,← Real.exp_add,← Real.exp_add]
      congr 1 <;> congr 1 <;> ring]
    simpa only [show (50 : ℝ)*(1/2)=25 by norm_num] using mul_le_mul h₁ h₂ (by norm_num) (Real.exp_pos _).le
  unfold g
  have h₈ : (8 : ℝ) ≤ 12 := by norm_num
  have hI := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h₈
    ((continuous_const (y := (25 : ℝ))).intervalIntegrable 8 12)
    (hcont.intervalIntegrable 8 12) (fun t ht => hlarge t ht.1)
  have hM : (∫ t in (8 : ℝ)..12, integrand m t) ≤ ∫ t in (0 : ℝ)..a, integrand m t :=
    intervalIntegral.integral_mono_interval (by norm_num) h₈ ha
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume) measurableSet_Ioc] with t ht
        exact hnonneg ht.1.le) (hcont.intervalIntegrable 0 a)
  rw [intervalIntegral.integral_const] at hI
  norm_num at hI
  linarith only [hI,hM]

theorem positiveLowerE_tail_pointwise {d : ℕ} {a m δ V : ℝ} (ha : 12 ≤ a)
    (hm : m ∈ Ioc (0 : ℝ) (1/2)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ 1/4) :
    let R := kernelRatio m a
    let j := curveJ m δ a
    let A₁ := lowerEOriginA₁ true m
    let A := lowerEOriginA₀ true m+a*A₁
    0 ≤ (j-1/2)/a-lowerEBound m δ+A*(curveW d m V a-(1-j+R/a))-A₁*|R| := by
  intro R j A₁ A
  have hapos : 0 < a := by linarith only [ha]
  have hpm : 0 < 1-m := by linarith only [hm.2]
  have kg : 100 ≤ g m a := positive_tail_g_ge_hundred hm.2 ha
  have kg₀ := (show (0 : ℝ) ≤ 100 by norm_num).trans kg
  have hδ₀ : 0 ≤ δ := by linarith only [hδ.1,hm.2]
  have hV₀ : 1 ≤ lowerEOriginVariance m δ := by
    have h := mul_nonneg (sub_nonneg.mpr hδ.1) hpm.le
    have hs := sq_nonneg (m-1/2)
    unfold lowerEOriginVariance
    nlinarith only [h,hs,hm.2]
  have hw : (50/13 : ℝ) ≤ curveW d m V a := by
    obtain ⟨hD,hW⟩ := compact_finite_scaledW_lower (d := d) (m := m) (s := a)
      (R := 1) (q := 1) (K := g m a) (ν := 1/4)
      zero_lt_one zero_lt_one (by norm_num) zero_le_one (hV₀.trans hV) hcap (by simp)
    norm_num only [one_mul] at hD hW
    apply le_trans ?_ hW
    exact (le_div_iff₀ hD).mpr (by linarith only [kg])
  have hI : 0 < integrand m a := mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hapos))
  have hR₀ : 0 ≤ R := div_nonneg kg₀ hI.le
  have hR : R ≤ 2 := by
    have hb := (kernelRatio_halfLine_bounds true ⟨hm.1,by linarith only [hm.2]⟩ hapos).2
    change |R| ≤ 1/(1-m) at hb
    rw [abs_of_nonneg hR₀] at hb
    exact hb.trans ((div_le_iff₀ hpm).mpr (by linarith only [hm.2]))
  have hj : 0 ≤ j := by
    unfold j curveJ
    exact mul_nonneg hR₀ (add_nonneg hδ₀ (div_nonneg zero_le_one (sub_pos.mpr (Real.one_lt_exp_iff.mpr hapos)).le))
  have hB : 1-j+R/a ≤ (7/6 : ℝ) := by
    have h : R/a ≤ (1/6 : ℝ) := (div_le_iff₀ hapos).mpr (by linarith only [ha,hR])
    linarith only [h,hj]
  have hdiff : (5/2 : ℝ) ≤ curveW d m V a-(1-j+R/a) := by linarith only [hw,hB]
  have heta : -(1/24 : ℝ) ≤ (j-1/2)/a := (le_div_iff₀ hapos).mpr (by linarith only [ha,hj])
  have hE : lowerEBound m δ ≤ 1/4 := by
    unfold lowerEBound
    linarith only [hm.2,hδ.2]
  have hA₀ : 0 ≤ lowerEOriginA₀ true m := by
    change 0 ≤ (302/10000 : ℝ)-(603/10000)*m
    linarith only [hm.2]
  have hA₁ : (88/10000 : ℝ) ≤ A₁ := by
    change (88/10000 : ℝ) ≤ (88/10000 : ℝ)+(494/10000)*m
    linarith only [hm.1]
  have hA₁₀ : 0 ≤ A₁ := le_trans (by norm_num) hA₁
  have hA : lowerEOriginA₀ true m+12*A₁ ≤ A := by
    have h := mul_le_mul_of_nonneg_right ha hA₁₀
    unfold A
    linarith only [h]
  have hprod := mul_le_mul hA hdiff (by positivity) (add_nonneg hA₀ (by positivity))
  have hmargin : (7/24 : ℝ) ≤ (5/2)*lowerEOriginA₀ true m+28*A₁ := by
    change 7/24 ≤ (5/2)*((302/10000 : ℝ)-(603/10000)*m)+
      28*((88/10000 : ℝ)+(494/10000)*m)
    linarith only [hm.1]
  rw [abs_of_nonneg hR₀]
  nlinarith only [hprod,heta,hE,mul_le_mul_of_nonneg_left hR hA₁₀,hmargin]

end Chord.AnalyticKernel
