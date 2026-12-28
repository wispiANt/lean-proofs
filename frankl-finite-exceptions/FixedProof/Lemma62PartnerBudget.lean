module

public import FixedProof.Lemma62Statements
public import FixedProof.Last.PredictB

@[expose] public section

open Finset LastTools

namespace Last

set_option maxHeartbeats 1500000 in
/-- The two sample fractions after fixing a terminal row are at most
four times the cut density scale. This uses the terminal layer sizes
and retains the exact populations of Proposition 60. -/
theorem lemma62_partner_fractions {r n m t u d K B : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (fit : (B : ℝ) ≤ (m : ℝ) / (64 * r)) {j : ℤ} (hj : |j| ≤ B)
    {X Y : Finset (Fin n)} (hX : X ⊆ IU n m) (hY : Y ⊆ OV n m)
    (szX : (X.card : ℤ) = K + j) (szY : (Y.card : ℤ) = (d : ℤ) - K - j) :
    ((t - 1 : ℕ) : ℝ) / (IU n m \ X).card ≤ 4 * r * h ∧
      ((u + t - 1 : ℕ) : ℝ) / (OV n m \ Y).card ≤ 4 * r * h := by
  let N : ℝ := ↑(n - m)
  have M0 := cut.m0'
  have N0 : 0 < N := by dsimp [N]; exact_mod_cast cut.N0
  have r3 := cut.r3
  have r0 : (0 : ℝ) < r := by linarith
  have h0 := cut.hh
  obtain ⟨_, _, _, _, hi, ho, _, _⟩ := cut.shares (by linarith only [cut.η1])
  have ho' : ((d : ℝ) - K) / N ≤ 1 / r + 2 * η := by
    rw [Nat.cast_sub cut.hKd] at ho
    linarith only [(abs_le.mp ho).2]
  have hi' : (K : ℝ) / m ≤ 1 / r + 2 * η := by linarith only [(abs_le.mp hi).2]
  have jsmall : |(j : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hj
  have iM : (m : ℝ) ≤ 2 * N := by
    have s := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - η by linarith only [cut.η1]) M0.le
    have e := cut.hN
    rw [← Nat.cast_sub cut.mn] at e
    linarith only [s, e]
  have jI : (j : ℝ) ≤ (m : ℝ) / (64 * r) := (le_abs_self _).trans (jsmall.trans fit)
  have jO : -(j : ℝ) ≤ N / (32 * r) := (neg_le_abs _).trans (jsmall.trans (fit.trans (by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right iM r0.le])))
  have coeff : (1 : ℝ) / r + 2 * η + 1 / (32 * r) ≤ 1 / 2 := by
    have a := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) r3
    have b := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 96)
      (show 96 ≤ 32 * (r : ℝ) by linarith)
    linarith only [a, b, cut.η1]
  have coeff' : (1 : ℝ) / r + 2 * η + 1 / (64 * r) ≤ 1 / 2 := by
    have e := one_div_le_one_div_of_le (show (0 : ℝ) < 32 * (r : ℝ) by positivity)
      (show 32 * (r : ℝ) ≤ 64 * r by linarith)
    linarith only [coeff, e]
  have XI : (X.card : ℝ) ≤ (m : ℝ) / 2 := by
    have ec : (X.card : ℝ) = K + j := by exact_mod_cast szX
    have b := (div_le_iff₀ M0).mp hi'
    have cc := mul_le_mul_of_nonneg_right coeff' M0.le
    rw [ec]
    linarith only [b, jI, cc, show (1 : ℝ) / (64 * r) * m = m / (64 * r) by ring]
  have YO : (Y.card : ℝ) ≤ N / 2 := by
    have ec : (Y.card : ℝ) = d - K - j := by exact_mod_cast szY
    have b := (div_le_iff₀ N0).mp ho'
    have cc := mul_le_mul_of_nonneg_right coeff N0.le
    rw [ec]
    linarith only [b, jO, cc, show (1 : ℝ) / (32 * r) * N = N / (32 * r) by ring]
  have remI : (m : ℝ) / 2 ≤ ((IU n m \ X).card : ℝ) := by
    rw [card_sdiff_of_subset hX, Nat.cast_sub (card_le_card hX), card_IU cut.mn]
    linarith only [XI]
  have remO : N / 2 ≤ ((OV n m \ Y).card : ℝ) := by
    rw [card_sdiff_of_subset hY, Nat.cast_sub (card_le_card hY), card_OV cut.mn]
    change _ ≤ N - (Y.card : ℝ)
    linarith only [YO]
  have tm : (t : ℝ) ≤ 2 * r * h * m := by
    have ub := (abs_le.mp cut.tm).2
    have e := mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith only [cut.η1])
      (show 0 ≤ (r : ℝ) * h by positivity)
    have b : (t : ℝ) / m ≤ 2 * r * h := by linarith only [ub, e]
    exact (div_le_iff₀ M0).mp b
  have un : (t : ℝ) + u ≤ 2 * r * h * N := by
    have ub := (abs_le.mp cut.tN).2
    rw [← Nat.cast_sub cut.mn] at ub
    change ((t : ℝ) + u) / N - (r : ℝ) * h ≤ _ at ub
    have e := mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith only [cut.η1])
      (show 0 ≤ (r : ℝ) * h by positivity)
    have b : ((t : ℝ) + u) / N ≤ 2 * r * h := by linarith only [ub, e]
    exact (div_le_iff₀ N0).mp b
  have kp : (0 : ℝ) ≤ 4 * (r : ℝ) * h := by positivity
  constructor
  · apply (div_le_iff₀ (by linarith only [M0, remI])).mpr
    have e := mul_le_mul_of_nonneg_left remI kp
    have ts : ((t - 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le t 1
    linarith only [e, ts, tm]
  · apply (div_le_iff₀ (by linarith only [N0, remO])).mpr
    have e := mul_le_mul_of_nonneg_left remO kp
    have ts : ((u + t - 1 : ℕ) : ℝ) ≤ (t : ℝ) + u := by
      exact_mod_cast (show u + t - 1 ≤ t + u by omega)
    linarith only [e, ts, un]

end Last
