module

import all Mathlib.Basic.Real.Basic
public import Chord.KernelOriginPowerErrors

@[expose] public section

/-! A normalized first-moment Taylor bound with an explicit fifth
power error, for the mean-slope tests. -/

open Set

namespace Chord.AnalyticKernel

theorem normalized_first_moment_le_half {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) :
    normalizedMoment 1 m a ∈ Icc (0 : ℝ) (1/2) := by
  have hψ : Continuous (fun x : ℝ => psi 1 x) := by
    unfold psi
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  let F (u : ℝ) := u^2*Real.exp (-m*a*(1-u))*psi 1 (a*u)
  have hF : Continuous F := by unfold F; fun_prop
  have hOn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : F u ∈ Icc (0 : ℝ) u := by
    have hP := psi_one_nonneg_le_one (mul_nonneg ha hu.1)
    have hE : Real.exp (-m*a*(1-u)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) ha)
        (sub_nonneg.mpr hu.2))
    have hPow : u^2 ≤ u := by
      have hh := mul_le_of_le_one_right hu.1 hu.2
      simpa only [pow_two] using hh
    exact ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hP.1,
      (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hP.2).trans
        ((mul_le_of_le_one_right (sq_nonneg _) hE).trans hPow)⟩
  change (∫ u in (0 : ℝ)..1, F u) ∈ Icc (0 : ℝ) (1/2)
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) (fun u hu => (hOn u hu).1),?_⟩
  apply (intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (show (0 : ℝ) ≤ 1 by norm_num)
    (hF.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _) (fun u hu => (hOn u hu).2)).trans_eq
  rw [show id = (fun x : ℝ => x^1) by funext x; simp,integral_pow]
  norm_num

theorem kernel_first_moment_origin_error {a m : ℝ} (ha : a ∈ Ioc 0 (1/16))
    (hm : m ∈ Icc (0 : ℝ) 1) :
    RationalError (a^5) (normalizedMoment 1 m a) (normalizedMomentTaylor 1 4 m a) 1 (1/300) := by
  let L := normalizedMoment 1 m a
  let L' := normalizedMomentTaylor 1 4 m a
  have ha₀ := ha.1.le
  have hcap : a^5 ≤ 1 := pow_le_one₀ ha₀ (ha.2.trans (by norm_num : (1/16 : ℝ) ≤ 1))
  have hL : L ∈ Icc 0 (1/2) := normalized_first_moment_le_half ha₀ hm.1
  have hLerr : |L-L'| ≤ a^5/300 := by
    have h := normalizedMomentTaylor_error 1 4 hm ha₀
    have h' : |L-L'| ≤ (a^5/120+(1+a^5/120)*(a^5/720))/3 := by
      simpa only [show (4+1 : ℕ).factorial=120 by decide,show (4+2 : ℕ).factorial=720 by decide,
        Nat.cast_ofNat,show 1+2=3 by norm_num] using h
    apply h'.trans
    have hh := mul_le_mul_of_nonneg_right hcap (pow_nonneg ha₀ 5)
    nlinarith only [hh,pow_nonneg ha₀ 5]
  have hLAbs := (abs_sub L (L-L')).trans
    (add_le_add (show |L| ≤ 1/2 by rw [abs_of_nonneg hL.1]; exact hL.2) hLerr)
  rw [sub_sub_cancel] at hLAbs
  refine ⟨?_,by decide +kernel,?_⟩
  · change |L'| ≤ (1 : ℝ)
    linarith only [hLAbs,hcap]
  · norm_num [Rat.cast_div,div_eq_mul_inv] at hLerr ⊢
    exact hLerr

end Chord.AnalyticKernel
