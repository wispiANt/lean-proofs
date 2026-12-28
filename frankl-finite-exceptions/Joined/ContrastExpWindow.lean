module

public import Mathlib.Tactic
public import Joined.ContrastAmplitudeDerivatives
public import Joined.LocalizedExpJets

@[expose] public section

namespace Window.Pairs
noncomputable section

/-- The actual contrast amplitude in §32.3 contributes a polynomial
factor and an exponential-linear factor to the joint jet bounds. -/
theorem contrast_exp_window_bound (C : ℝ) (hC : 0 ≤ C)
    (t w : ℝ) (hw : |w| ≤ 2) (n : ℕ) (hn : n ≤ 8) :
    ‖iteratedFDeriv ℝ n
      (fun p : ℝ × ℝ => Real.exp (C*Real.sqrt (1+p.1^2)*p.2)) (t,w)‖ ≤
      n.factorial * Real.exp (2*(1+C)*(1+|t|)) *
        (12*(1+C)*((8 : ℕ).factorial : ℝ)^2)^n * (1+|t|)^(2*n) := by
  let A (t : ℝ) := C * Real.sqrt (1+t^2)
  let M := (1+C)*(1+|t|)
  let Q := ((8 : ℕ).factorial : ℝ)^2
  let R := 3*Q*(1+|t|)
  have hM : 1 ≤ M := by
    dsimp [M]
    nlinarith only [mul_nonneg hC (abs_nonneg t), hC, abs_nonneg t]
  have hQ : 1 ≤ Q := by norm_num [Q, Nat.factorial]
  have hR : 1 ≤ R := by
    dsimp only [R]
    nlinarith [mul_nonneg (show 0 ≤ Q by linarith) (abs_nonneg t)]
  have hs : ContDiff ℝ ⊤ (fun t : ℝ => 1+t^2) := by fun_prop
  have hA : ContDiff ℝ ⊤ A := contDiff_const.mul (hs.sqrt (fun t => by positivity))
  have hj (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i A t‖ ≤ M * R^i := by
    refine (contrast_amplitude_derivative_bound C t hC i).trans ?_
    have hQ' : ((i.factorial : ℝ)^2) ≤ Q^i := by
      rcases i.eq_zero_or_pos with rfl | hip
      · simp
      · have hfac : (i.factorial : ℝ) ≤ (8 : ℕ).factorial := by
          exact_mod_cast Nat.factorial_le (hi.trans hn)
        have h := pow_le_pow_left₀ (by positivity) hfac 2
        exact h.trans (by simpa using pow_le_pow_right₀ hQ hip)
    have hrw : R^i = Q^i * (3*(1+|t|))^i := by
      rw [show R = Q*(3*(1+|t|)) by dsimp [R]; ring, mul_pow]
    rw [hrw]
    calc
      _ = (C*(1+|t|)) * (i.factorial : ℝ)^2 * (3*(1+|t|))^i := by ac_rfl
      _ ≤ M * Q^i * (3*(1+|t|))^i := by
        gcongr
        dsimp [M]
        nlinarith [abs_nonneg t]
      _ = _ := by ring
  refine (localized_exp_jet_bound A n (hA.of_le (by simp)) t w M R hw hM hR hj).trans_eq ?_
  have hbase : 4*M*R = (12*(1+C)*Q)*(1+|t|)^2 := by dsimp [M,R]; ring
  rw [hbase, mul_pow, ← pow_mul]
  dsimp [M,Q]
  rw [show 2*((1+C)*(1+|t|)) = 2*(1+C)*(1+|t|) by ring]
  ring

end
end Window.Pairs
