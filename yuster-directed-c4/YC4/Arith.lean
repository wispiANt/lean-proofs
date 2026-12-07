module

public import YC4.Defs

@[expose] public section

/-! # final inequality

Completing the square in `β` (`d = βN` dead vertices) and the exact margin
`m/60 - λ - (K-1) - 5/2 - (13m)²/(50a₀) = 326770591791365/945816454 > 0`. No bound on `d`
is needed. Expected tools: `nlinarith`, `norm_num`, `positivity`. -/

namespace YusterC4

/-- Lemma 4.14 + §5: from the cover identity (Packing), Lemma 4.3 (Averaging) and Lemma 4.13
(Layer), the cover is larger than `2U = 2N(3a₀+4m+5h)/12`. -/
theorem final_arith (c rl rmh dz d : ℕ)
    (hcov : N * (a0 + degM + degH) + dz ≤ c + rl + rmh)
    (hL : 2 * N * rl + a0 * d ^ 2 ≤ N ^ 2 * (a0 + 5))
    (hMH : 5 * rmh ≤ 5 * dz + N * (5 * (K - 1) + 5 * lam + 2 * degM) + 13 * degM * d) :
    2 * (N * (3 * a0 + 4 * degM + 5 * degH)) < 12 * c := by
  by_contra! hneg
  have hc : (N : ℝ) * (a0 + degM + degH) + dz ≤ (c : ℝ) + rl + rmh := by
    exact_mod_cast hcov
  have hr : 2 * (N : ℝ) * rl + (a0 : ℝ) * (d : ℝ)^2 ≤ (N : ℝ)^2 * (a0 + 5) := by
    exact_mod_cast hL
  have hk : ((K - 1 : ℕ) : ℝ) = 6250 := by norm_num [K, b]
  have hm : 5 * (rmh : ℝ) ≤ 5 * dz +
      (N : ℝ) * (5 * ((K - 1 : ℕ) : ℝ) + 5 * lam + 2 * degM) + 13 * degM * (d : ℝ) := by
    exact_mod_cast hMH
  have hn : 12 * (c : ℝ) ≤ 2 * ((N : ℝ) * (3 * a0 + 4 * degM + 5 * degH)) := by
    exact_mod_cast hneg
  have hN : 0 < (N : ℝ) := by
    have h : 0 < N := Nat.mul_pos (Nat.pow_pos (by norm_num [q]))
      (Nat.pow_pos (by norm_num))
    exact_mod_cast h
  have ha : (a0 : ℝ) = 1099511627775 := by norm_num [a0, s]
  norm_num [ha, hk, degM, degH, lam, t, b] at hc hr hm hn
  have hs := mul_nonneg (show (0 : ℝ) ≤ 1099511627775 / 2 by norm_num)
    (sq_nonneg ((d : ℝ) - (423150000 / (5 * 1099511627775)) * (N : ℝ)))
  have hp := mul_pos (show (0 : ℝ) < 326770591791365 / 945816454 by norm_num)
    (sq_pos_of_pos hN)
  nlinarith only [mul_le_mul_of_nonneg_left hc hN.le, hr,
    mul_le_mul_of_nonneg_left hm hN.le, mul_le_mul_of_nonneg_left hn hN.le, hs, hp]

#print axioms final_arith

end YusterC4
