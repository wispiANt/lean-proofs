module

public import Chord.KernelSmallError

@[expose] public section

/-! The error factor a^5 for the primitive order-four Taylor polynomials. -/

open Set

namespace Chord.AnalyticKernel

theorem kernel_origin_power_errors {a m : ℝ} (ha : a ∈ Ioc 0 (1/16))
    (hm : m ∈ Icc (0 : ℝ) 1) :
    RationalError (a^5) (psi 1 a) (normalizedPsiTaylor 4 a) 2 (1/720) ∧
    RationalError (a^5) (normalizedMoment 0 m a) (normalizedMomentTaylor 0 4 m a) 1 (1/200) ∧
    RationalError (a^5) (Real.exp (-(m*a))) (expTaylor 4 (-(m*a))) 2 (1/120) := by
  obtain ⟨hP,hK,_,hq⟩ := normalized_kernel_small_errors ha hm
  have ha₀ := ha.1.le
  have ha₁ := ha.2.trans (by norm_num : (1/16 : ℝ) ≤ 1)
  have ha₅ : 0 ≤ a^5 := pow_nonneg ha₀ _
  have hcap : a^5 ≤ 1 := pow_le_one₀ ha₀ ha₁
  have hPerr : |psi 1 a-normalizedPsiTaylor 4 a| ≤ a^5/720 := by
    simpa only [normalizedPsiTaylor,show (4+2 : ℕ).factorial=720 by decide,Nat.cast_ofNat]
      using normalized_Y_error 4 ha₀
  have hKerr : |normalizedMoment 0 m a-normalizedMomentTaylor 0 4 m a| ≤ a^5/200 := by
    have h := normalizedMomentTaylor_error 0 4 hm ha₀
    have h' : |normalizedMoment 0 m a-normalizedMomentTaylor 0 4 m a| ≤
        (a^5/120+(1+a^5/120)*(a^5/720))/2 := by
      simpa only [show (4+1 : ℕ).factorial=120 by decide,show (4+2 : ℕ).factorial=720 by decide,
        Nat.cast_ofNat,zero_add] using h
    apply h'.trans
    have hh := mul_le_mul_of_nonneg_right hcap ha₅
    nlinarith only [hh,ha₅]
  have hqerr : |Real.exp (-(m*a))-expTaylor 4 (-(m*a))| ≤ a^5/120 := by
    have hz := exp_neg_taylor_error 4 (mul_nonneg hm.1 ha₀)
    have hz' : |Real.exp (-(m*a))-expTaylor 4 (-(m*a))| ≤ (m*a)^5/120 := by
      simpa only [show (4+1 : ℕ).factorial=120 by decide,Nat.cast_ofNat] using hz
    exact hz'.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hm.1 ha₀) (mul_le_of_le_one_left ha₀ hm.2) _)
      (by norm_num))
  refine ⟨⟨hP.magnitude_bound,by decide +kernel,?_⟩,
    ⟨hK.magnitude_bound,by decide +kernel,?_⟩,⟨hq.magnitude_bound,by decide +kernel,?_⟩⟩
  · norm_num [Rat.cast_div,div_eq_mul_inv] at hPerr ⊢
    exact hPerr
  · norm_num [Rat.cast_div,div_eq_mul_inv] at hKerr ⊢
    exact hKerr
  · norm_num [Rat.cast_div,div_eq_mul_inv] at hqerr ⊢
    exact hqerr

end Chord.AnalyticKernel
