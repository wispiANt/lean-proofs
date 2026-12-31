module
public import OneSymbol.Window

@[expose] public noncomputable section
namespace OneSymbol
open Real

theorem cost_estimate {s A : ℝ} (hs : 100 ≤ s) (ha : s ≤ A) :
    log 2 + costBound s (4*A) (2*A/(s/100)) ≤ 500*A * (log s/s) := by
  have hs0 : 0 < s := by linarith
  have ha0 : 0 < A := by linarith
  have h1 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h2 : 1 ≤ log s := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    have he := log_le_log (by norm_num : (0:ℝ)<2^2) (by linarith : (2:ℝ)^2 ≤ s)
    rw [log_pow] at he
    norm_num at he
    linarith
  have hm : 2*A/(s/100) ≤ 2*A := div_le_self (by positivity) (by linarith)
  have hp := mul_le_mul_of_nonneg_left h2 ha0.le
  unfold costBound
  have he : 2 * (2*A/(s/100)) * log s = 400*A*log s/s := by field_simp; ring
  rw [he,← mul_div_assoc (500*A) (log s) s]
  have hx : log 2 ≤ A/s := h1.trans ((le_div_iff₀ hs0).mpr (by linarith))
  apply (add_le_add_left hx _).trans
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hs0.le

theorem loss_estimate {D D₀ N s M : ℝ} (hd : 0 < D₀)
    (hn : 1 ≤ N) (hs : 100 ≤ s) (hsn : s ≤ N) (hD : D ≤ D₀*N)
    (h : exp (-D) ≤ exp (N-4*((D₀+2)*N)/2) + exp (-((D₀+2)*N)) +
      M * exp (costBound s (4*((D₀+2)*N)) (2*((D₀+2)*N)/(s/100)))) :
    exp (-(D + 500*(D₀+2)*N * (log s/s))) ≤ M := by
  let A := (D₀+2)*N
  let c := costBound s (4*A) (2*A/(s/100))
  have ha : N ≤ A := by unfold A; nlinarith
  have ht : exp (N-4*A/2) ≤ exp (-A) := exp_le_exp.mpr (by linarith)
  have h2 : 4 ≤ exp 2 := by
    have he : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith
  have he : 4 * exp (-A) ≤ exp (-D) := by
    apply (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    unfold A
    linarith
  change exp (-D) ≤ exp (N-4*A/2) + exp (-A) + M * exp c at h
  have hmain : exp (-D) ≤ M * (2 * exp c) := by linarith
  have hcost : log 2 + c ≤ 500*(D₀+2)*N * (log s/s) := by
    rw [mul_assoc 500]
    exact cost_estimate hs (hsn.trans ha)
  apply (exp_le_exp.mpr (show -(D + 500*(D₀+2)*N * (log s/s)) ≤
    -D - (log 2 + c) by linarith)).trans
  rw [exp_sub,exp_add,exp_log (by norm_num : (0:ℝ)<2),div_le_iff₀ (by positivity)]
  exact hmain

end OneSymbol
