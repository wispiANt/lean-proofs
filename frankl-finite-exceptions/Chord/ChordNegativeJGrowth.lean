module

public import Chord.ChordNegativeJDerivative
public import Chord.ChordCurveIntegrationBounds

@[expose] public section

open Set

namespace Chord.AnalyticKernel

theorem one_add_pow_le_growthEnvelope (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (1+a)^n ≤ 2^n*(1+a^n) := by
  by_cases h : a ≤ 1
  · calc
      (1+a)^n ≤ 2^n := pow_le_pow_left₀ (by positivity) (by linarith only [h]) n
      _ ≤ 2^n*(1+a^n) := le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (pow_nonneg ha _))
  · have h₁ : 1 ≤ a := (lt_of_not_ge h).le
    calc
      (1+a)^n ≤ (2*a)^n := pow_le_pow_left₀ (by positivity) (by linarith only [h₁]) n
      _ = 2^n*a^n := mul_pow _ _ _
      _ ≤ 2^n*(1+a^n) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem negativeRatio_mul_negativeJDerivative_bound {m δ a : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    |negativeRatio m a*negativeJDerivative m δ a| ≤ (5+6*|δ|)*(1+a)^2 := by
  let Y := 1-Real.exp (-a)
  let Q := negativeKernelQuotient m a
  let R := negativeRatio m a
  let U := 1-2*Q+(2-m)*R
  obtain ⟨hR, hRa⟩ := negativeRatio_range hm ha
  obtain ⟨hQ, hQa⟩ := negativeKernelQuotient_range hm ha
  have hY : 0 ≤ Y := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))
  have hY₁ : Y ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hcomplement : 0 ≤ 1-Y := sub_nonneg.mpr hY₁
  have hcomplement₁ : 1-Y ≤ 1 := sub_le_self _ hY
  have hR₀ : 0 ≤ (2-m)*R := mul_nonneg (by linarith only [hm.2]) hR.le
  have hR₁ : (2-m)*R ≤ 2*a :=
    (mul_le_mul_of_nonneg_right (by linarith only [hm.1] : 2-m ≤ 2) hR.le).trans
      (mul_le_mul_of_nonneg_left hRa (by norm_num))
  have hU : |U| ≤ 2*(1+a) := by
    apply abs_le.mpr
    unfold U
    constructor <;> linarith only [hR₀,hR₁,hQ.le,hQa]
  have hW : |1-δ*Y| ≤ 1+|δ| := by
    apply (abs_sub _ _).trans
    rw [abs_one,abs_mul,abs_of_nonneg hY]
    exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg δ) hY₁) _
  have hYproduct : Y*(1-Y) ≤ 1 :=
    (mul_le_of_le_one_right hY hcomplement₁).trans hY₁
  have he : R*negativeJDerivative m δ a = Q*U*(1-δ*Y)-δ*Q^2*Y*(1-Y) :=
    negativeRatio_mul_negativeJDerivative ha
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hQ,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg Q),
    abs_of_nonneg hY,abs_of_nonneg hcomplement]
  have h₁ : Q*|U| *|1-δ*Y| ≤ (1+a)*(2*(1+a))*(1+|δ|) :=
    mul_le_mul (mul_le_mul hQa hU (abs_nonneg _) (by positivity)) hW
      (abs_nonneg _) (by positivity)
  have h₂ : |δ| *Q^2*Y*(1-Y) ≤ |δ| *(1+a)^2 := by
    rw [mul_assoc (|δ| *Q^2)]
    exact (mul_le_of_le_one_right (by positivity) hYproduct).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ.le hQa 2) (abs_nonneg δ))
  have hgap : 0 ≤ (3+3*|δ|)*(1+a)^2 := by positivity
  nlinarith only [h₁,h₂,hgap]

end Chord.AnalyticKernel
