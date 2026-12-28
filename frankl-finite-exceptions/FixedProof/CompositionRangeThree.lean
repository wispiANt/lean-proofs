module

public import FixedProof.Compose.Test57
public import FixedProof.Step.Light
public import FixedProof.CutLongWindow

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

set_option maxHeartbeats 600000 in
/-- Verify the numerical hypotheses of the long-clip composition
theorem at a sufficiently good cut. -/
theorem Cut.composition_long {r n m t u d K L : ℕ} {h η S A : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (frame : Frame r n t u d m K L)
    (A2r : 2 * (r : ℝ) ≤ A) (S1 : 1 ≤ S) (SP : S ≤ √(m : ℝ))
    (small : 192 * A * (r : ℝ) ^ 2 * η ≤ 1) (big : 8 * (r : ℝ) ^ 2 ≤ √(m : ℝ))
    {c : Fin n → ℝ} (cen : Centred m c) (cb : ∀ x, |c x| ≤ A)
    (cq : normSq c ≤ A * S ^ 2) :
    Long r n t u d m K L c S h A := by
  have A1 : 1 ≤ A := by linarith only [A2r, cut.r3]
  have A0 : 0 ≤ A := by linarith
  have hN : (m : ℝ) ≤ 2 * (n - m : ℕ) := by
    rw [cut.N_cast]
    have x := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - η by linarith only [cut.η1]) cut.m0'.le
    linarith only [x, cut.hN]
  have S2 : S ^ 2 ≤ m := (pow_le_pow_left₀ (by linarith) SP 2).trans_eq
    (Real.sq_sqrt cut.m0'.le)
  have Q := cut.t_small
  have hT : (t : ℝ) ≤ A * h * m := by
    have a : (1 + η) * ((r : ℝ) * h) ≤ A * h := by
      have b := mul_le_mul_of_nonneg_right (show 1 + η ≤ 2 by linarith only [cut.η1])
        (mul_nonneg (Nat.cast_nonneg r) cut.hh.le)
      nlinarith only [b, mul_le_mul_of_nonneg_right A2r cut.hh.le]
    exact cut.t_le.trans (mul_le_mul_of_nonneg_right a cut.m0'.le)
  have hU : (t : ℝ) + u ≤ A * h * (n - m : ℕ) := by
    rw [cut.N_cast]
    have hn : 0 ≤ (n : ℝ) - m := cut.N0'.le
    have e := mul_le_mul_of_nonneg_right A2r (mul_nonneg cut.hh.le hn)
    exact Q.2.1.trans (by nlinarith only [e])
  have mm : 64 * (r : ℝ) ^ 4 ≤ m := by
    have a := pow_le_pow_left₀ (show (0 : ℝ) ≤ 8 * (r : ℝ) ^ 2 by positivity) big 2
    rw [Real.sq_sqrt cut.m0'.le] at a
    nlinarith only [a]
  have im : 1 / (m : ℝ) ≤ η := by
    have P1 : 1 ≤ √(m : ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast cut.m0)
    refine le_trans ?_ cut.P_inv_le
    apply one_div_le_one_div_of_le cut.P0
    have a := le_mul_of_one_le_right cut.P0.le P1
    rwa [← sq, Real.sq_sqrt cut.m0'.le] at a
  have wh : 6 * A * (h + 1 / m) ≤ 1 / (16 * (r : ℝ) ^ 2) := by
    have a := mul_le_mul_of_nonneg_left (add_le_add cut.hhη im) (show 0 ≤ 6 * A by positivity)
    rw [le_div_iff₀ (by have := cut.r3; positivity)]
    nlinarith only [small, mul_le_mul_of_nonneg_right a (show 0 ≤ 16 * (r : ℝ) ^ 2 by positivity)]
  exact ⟨frame, A1, S1, S2, cut.hh.le, hN.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ A by linarith only [A2r, cut.r3])
      (show 0 ≤ ((n - m : ℕ) : ℝ) by positivity)]), hT, hU, mm, wh, cen, cb, cq⟩

/-- The bounded cap tilt used in the first branch is admissible at the
actual density scale, and inherits the norm bound of the normalized score. -/
theorem Cut.composition_cap {r n m t u d K : ℕ} {h η S C e : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    {c : Fin n → ℝ} (e0 : 0 < e) (e1 : e ≤ 1)
    (C0 : 0 ≤ C) (S1 : 1 ≤ S) (cq : √(normSq c) ≤ C * S)
    (small : 20 * r * (2 * r * (1 + 2 * C) * (S * HH h m)) ≤ e) :
    Mildly r n t u m (cap m e c) e (2 * r * h) (2 * r * (1 + 2 * C) * (S * HH h m)) := by
  apply cut.mildly e0 e1 S1 (show 0 ≤ 2 * C by positivity) _ _ _ small
  · intro i hi
    rw [cap_eq, ite_eq_left hi]
    exact min_le_left _ _
  · intro i hi
    rw [cap_eq, ite_eq_right hi]
    rw [show -1 + e = -(1 - e) by ring]
    exact le_max_left _ _
  · calc
      _ ≤ √(4 * normSq c) := Real.sqrt_le_sqrt (cap_normSq m e1 c)
      _ = 2 * √(normSq c) := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left cq (by norm_num : (0 : ℝ) ≤ 2)]

end Last
