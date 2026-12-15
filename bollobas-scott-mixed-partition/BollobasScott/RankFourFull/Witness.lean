module

public import BollobasScott.RankFourFull.Energy

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset FiniteSchedule
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l B : ι → ℝ} {u μ : State ι → ℝ} {i j k : ι}

/-- When no singleton needs payment, one of the first two witness
certificates covers all triple weights, including the case H = 0. -/
private theorem no_stars {v b H T r W d : ℝ}
    (hv : 0 < v) (hh : 0 ≤ H) (ht : 0 ≤ T) (sq : r^2 ≤ 2*v*H*T)
    (hd : 0 < d) (en : v/2 ≤ d*(b-8/5*v)) (cost : d*H ≤ W) :
    r - T*(b-8/5*v) ≤ W := by
  rcases hh.eq_or_lt with zero|pos
  · rw [← zero] at cost sq
    have hn : 0 ≤ b-8/5*v := by
      by_contra! h
      have neg := mul_neg_of_pos_of_neg hd h
      linarith
    nlinarith [mul_nonneg ht hn]
  have aux : 0 < 2*d*H := by positivity
  apply le_of_mul_le_mul_left _ aux
  linarith only [sq,sq_nonneg (r-2*d*H),mul_le_mul_of_nonneg_right en (mul_nonneg hh ht),
    mul_le_mul_of_nonneg_left cost aux.le]

/-- One shared witness mass H. W is the total saving on those same
witnesses. The three lower bounds are alternatives and are never summed. -/
theorem witness_budget {v b H T r W : ℝ} (n : ℕ)
    (hv : 0 < v) (cap : v ≤ 225/1000) (hb : 16/5*v ≤ b)
    (hh : 0 ≤ H) (ht : 0 ≤ T)
    (sq : r^2 ≤ v*(64*(n:ℝ)*H^2 + 2*H*T))
    (save₁ : 295/1000*H ≤ W)
    (save₂ : (313/1000-2/5*(b-16/5*v))*H ≤ W)
    (save₃ : (16/25+8*(2*v/(16/25)-b))*H ≤ W) :
    r - 8*(n:ℝ)*H*b - T*(b-8/5*v) ≤ W := by
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero] at sq ⊢
    have sq' : r^2 ≤ 2*v*H*T := by linarith only [sq]
    by_cases big : 33/10*v ≤ b
    · exact no_stars (b := b) hv hh ht sq' (by norm_num : (0:ℝ) < 295/1000)
        (by linarith) save₁
    have m := CubicBudget.smallWitness (x := b/v) (v := v)
      ((le_div_iff₀ hv).mpr (by linarith)) ((div_le_iff₀ hv).mpr (by linarith))
      (by linarith)
    have en : v/2 ≤ (313/1000-2/5*(b-16/5*v))*(b-8/5*v) := by
      rw [mul_assoc (0.4 : ℝ),sub_mul _ _ v,div_mul_cancel₀ b hv.ne'] at m
      have e := mul_le_mul_of_nonneg_left m hv.le
      rw [← mul_assoc, mul_comm v (b/v-1.6),sub_mul _ _ v,div_mul_cancel₀ b hv.ne'] at e
      linarith only [e]
    exact no_stars (b := b) hv hh ht sq' (by linarith : 0 < 313/1000-2/5*(b-16/5*v)) en save₂
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast h
  rcases hh.eq_or_lt with zero|pos
  · rw [← zero] at sq save₁ ⊢
    nlinarith [mul_nonneg ht (show 0 ≤ b-8/5*v by linarith)]
  have m : r ≤ 16/25*H + 8*(n:ℝ)*H*(25/8*v) + T*(25/32*v) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (32/25:ℝ)*H)
    linarith only [sq,sq_nonneg (r-32/25*H)]
  linarith only [m,save₃,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) hh) (show 0 ≤ b-25/8*v by linarith),
    mul_nonneg ht (show 0 ≤ b-8/5*v-25/32*v by linarith)]

end
end BollobasScott.RankFour.Full
