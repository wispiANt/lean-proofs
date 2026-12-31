module
public import OneSymbol.Scales
public import OneSymbol.Conversion

@[expose] public noncomputable section
namespace OneSymbol
open Real
variable {h D x : ℝ} {n k : ℕ}

def threshold (h D : ℝ) := (10:ℝ)^13 + h + 200/h + D + 2

theorem window (hh : 0 < h) (hd : 0 < D) (hk : 3 ≤ k) (hn : 0 < n)
    (hx : threshold h D ≤ log k / 100)
    (hc : |(k:ℝ)^2 * log k / n - h| ≤ h/2) :
    let x := log k / 100
    let N := (n:ℝ) / k
    10^13 ≤ x ∧ 1 ≤ N ∧ exp (100*x) ≤ N ∧
      Nonempty (Plan n (1/((k:ℝ)-1)) (exp (-((D+2)*N))) (4*((D+2)*N)) (2*((D+2)*N)/x)) := by
  let x := log k / 100
  let N := (n:ℝ)/k
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hx' : (10:ℝ)^13+h+200/h+D+2 ≤ x := hx
  have hh' : 0 < 200/h := by positivity
  have hx0 : 10^13 ≤ x := by linarith
  have hlog : log k = 100*x := by unfold x; ring
  have he : (k:ℝ) = exp (100*x) := by rw [← hlog,exp_log hk0]
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  have hkn : (k:ℝ)^2 ≤ n := by
    have hr := (div_le_iff₀ hn0).mp
      (show (k:ℝ)^2 * log k / n ≤ 3*h/2 by linarith)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 3*h/2 by positivity)
    exact (mul_le_mul_of_nonneg_left (by linarith : 3*h/2 ≤ log k)
      (sq_nonneg (k:ℝ))).trans (by linarith)
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2:ℝ) ≤ n by nlinarith)
  have hlo : (k:ℝ) ≤ N := (le_div_iff₀ hk0).mpr (by nlinarith)
  have hupp : (n:ℝ) ≤ (k:ℝ)^2 * exp (2*x) := by
    have hr := (le_div_iff₀ hn0).mp
      (show h/2 ≤ (k:ℝ)^2 * log k / n by linarith)
    have hx1 : x ≤ exp x := by linarith [add_one_le_exp x]
    have hx2 : 200/h ≤ exp x := by linarith
    have hp := mul_le_mul hx2 hx1 (by linarith : 0 ≤ x) (exp_pos _).le
    rw [← exp_add,← two_mul,div_mul_eq_mul_div,div_le_iff₀ hh] at hp
    apply le_of_mul_le_mul_left _ (half_pos hh)
    refine hr.trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hN : N ≤ exp (102*x) := by
    rw [show 102*x = 100*x + 2*x by ring,exp_add,← he]
    exact (div_le_iff₀ hk0).mpr (by linarith)
  have hA : (D+2)*N ≤ exp (103*x) := by
    rw [show 103*x = x + 102*x by ring,exp_add]
    exact mul_le_mul (by linarith [add_one_le_exp x]) hN (by linarith) (exp_pos _).le
  have hlogn : log ((n:ℝ)+1) ≤ 203*x := by
    rw [log_le_iff_le_exp (by positivity),show 203*x = 202*x+x by ring,exp_add]
    rw [he,← exp_nat_mul,← exp_add] at hupp
    norm_num at hupp
    have h202 : (n:ℝ) ≤ exp (202*x) := by convert hupp using 2; ring
    have h2 : 2 ≤ exp x := by linarith [add_one_le_exp x]
    nlinarith [mul_le_mul h202 h2 (by norm_num) (exp_pos _).le]
  have heN : exp (100*x) ≤ N := he ▸ hlo
  exact ⟨hx0,by change 1 ≤ N; linarith,heN,
    plan_exists hx0 he hlogn hn2 (by nlinarith : exp (100*x) ≤ (D+2)*N) hA⟩

end OneSymbol
