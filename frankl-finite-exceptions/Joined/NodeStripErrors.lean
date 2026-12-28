module

public import Joined.NodeStripPower

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_strip_errors (d i P A C s θ c D : ℝ)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hP : 0 < P) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (hc : 2*θ ≤ c)
    (hs : 4*(C+1) ≤ s*θ*P^2)
    (hstrip : d ≤ A/P*Real.exp (C*(i/P)^2))
    (htail : 10*P ≤ |i| → d ≤ Real.exp (-s*i^2/4))
    (hD : 0 ≤ D) (hD' : A/P*Real.exp (100*(C+1)+1) ≤ D^(1+θ)) :
    let R := A/P*Real.exp (100*(C+1)+1)*D^θ*Real.exp (-|i|/P)
    d ≤ D ∧ d^(5/4:ℝ) ≤ R ∧ d^(1+c) ≤ R ∧
      (|i| ≤ P → d ≤ A/P*Real.exp (C+1)*Real.exp (-|i|/P)) := by
  intro R
  have h := node_strip_power d i P A C s θ hd hd' hP hA hC hθ hs hstrip htail
  have hmax : d ≤ D := by
    apply (Real.rpow_le_rpow_iff hd hD (by linarith : 0 < 1+θ)).mp
    exact h.trans ((mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hP.le))).trans hD')
  have hpow : d^(1+θ+θ) ≤ R := by
    rw [Real.rpow_add_of_nonneg hd (by linarith) hθ.le]
    unfold R
    rw [mul_right_comm _ (D^θ)]
    exact mul_le_mul h (Real.rpow_le_rpow hd hmax hθ.le) (by positivity) (by positivity)
  refine ⟨hmax,(Real.rpow_le_rpow_of_exponent_ge' hd hd' (by linarith : 0 ≤ 1+θ+θ) (by linarith)).trans hpow,
    (Real.rpow_le_rpow_of_exponent_ge' hd hd' (by linarith : 0 ≤ 1+θ+θ) (by linarith)).trans hpow,?_⟩
  intro hi
  refine hstrip.trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have ha : |i/P| ≤ 1 := by rw [abs_div,abs_of_pos hP,div_le_one hP];exact hi
  have hb : (i/P)^2 ≤ 1 := by nlinarith [sq_abs (i/P),abs_nonneg (i/P)]
  rw [neg_div]
  linarith [mul_le_mul_of_nonneg_left hb hC,(div_le_one hP).mpr hi]

end Window.Pairs
