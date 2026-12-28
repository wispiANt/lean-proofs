module

public import Mathlib.Tactic

@[expose] public section

namespace WindowTree

/-- The two failure terms in the bounded first clip are uniformly
small when L is chosen after q. No rate of convergence of the
population or of the rank probabilities is needed for this step. -/
theorem bounded_clip_failure_error (q J : ℕ) (L M δ D E e : ℝ)
    (hq : 0 < q) (hJ : 2 ≤ J) (hL : 0 < L) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (he : 0 < e) (hM : M = 4*q*L) (hδL : L*δ ≤ D) :
    160*M*(δ/(q : ℝ)^(J-1 : ℕ))+E*M*δ^(1+e) ≤
      640*D/(q : ℝ)^(J-2 : ℕ)+4*q*E*D*(D/L)^e := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hδ' : δ ≤ D/L := (le_div_iff₀ hL).mpr (by rwa [mul_comm])
  have hPow : δ^e ≤ (D/L)^e := Real.rpow_le_rpow hδ hδ' he.le
  have hδδ : δ^(1+e) = δ*δ^e := by
    rcases hδ.eq_or_lt with hh | hh
    · rw [← hh,Real.zero_rpow (by linarith : 1+e ≠ 0),zero_mul]
    · rw [Real.rpow_add hh,Real.rpow_one]
  have hpowQ : (q : ℝ)^(J-1 : ℕ) = (q : ℝ)*(q : ℝ)^(J-2 : ℕ) := by
    rw [show J-1 = J-2+1 by omega,pow_succ,mul_comm]
  apply add_le_add
  · rw [hM,hpowQ]
    have hqpow : (q : ℝ)^(J-2 : ℕ) ≠ 0 := (pow_pos hq' _).ne'
    calc
      _ = 640*(L*δ)/(q : ℝ)^(J-2 : ℕ) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδL (by norm_num)) (by positivity)
  · rw [hM,hδδ]
    calc
      _ = (4*(q : ℝ)*E)*(L*δ)*δ^e := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hδL (by positivity)) hPow
        (Real.rpow_nonneg hδ _) (by positivity)

end WindowTree
