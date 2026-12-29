module
public import Critical.GroupCovariance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology Critical.Cert
namespace Critical.TwoRow
variable {x τ α ε q : ℝ}

def J (x : ℝ) := x*√(1-log x)

theorem power_gap (hx : x ∈ Set.Icc (0:ℝ) 1) (t : 0 < τ) (h : τ ≤ 1/3) :
    (x^(1/(1+τ)))^2-x^2 ≤ 6*τ*(J x)^2+64*τ^2*x := by
  rcases hx.1.eq_or_lt with e|y
  · rw [← e,zero_rpow (by positivity : 1/(1+τ) ≠ 0)]; simp [J]
  let L := -log x
  have l : 0 ≤ L := neg_nonneg.mpr (log_nonpos y.le hx.2)
  let d := 2*τ*L/(1+τ)
  have u : 0 ≤ d := by unfold d; positivity
  have b : d ≤ 2*τ*L := div_le_self (by positivity) (by linarith)
  have c : (x^(1/(1+τ)))^2 = exp d*x^2 := by
    rw [rpow_def_of_pos y,← exp_nat_mul]
    conv_rhs => rhs; rw [← exp_log y,← exp_nat_mul]
    rw [← exp_add]
    congr 1
    unfold d L
    push_cast; field_simp; ring
  by_cases a : 2*τ*L ≤ 1
  · have w : exp d-1 ≤ 3*d := by
      have v := mul_le_mul_of_nonneg_left (add_one_le_exp (-d)) (exp_pos d).le
      rw [← exp_add,add_neg_cancel,exp_zero] at v
      have g : exp d ≤ 3 := (exp_le_exp.mpr (b.trans a)).trans (by linarith [exp_one_lt_d9])
      linarith [mul_le_mul_of_nonneg_left g u]
    have g : (J x)^2 = x^2*(1+L) := by
      rw [J,mul_pow,sq_sqrt (by unfold L at l; linarith)]; unfold L; ring
    rw [c,g]
    linarith only [mul_le_mul_of_nonneg_right (w.trans (mul_le_mul_of_nonneg_left b
      (by norm_num : (0:ℝ) ≤ 3))) (sq_nonneg x),mul_nonneg t.le (sq_nonneg x),
      mul_nonneg (sq_nonneg τ) y.le]
  have m : 1 ≤ 8*τ*exp (L/4) := by
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (L/4)) t.le]
  have j : (x^(1/(1+τ)))^2 ≤ x*exp (-(L/2)) := by
    rw [rpow_def_of_pos y,← exp_nat_mul]
    conv_rhs => lhs; rw [← exp_log y]
    rw [← exp_add,exp_le_exp]
    unfold L at *
    push_cast; field_simp
    nlinarith
  have g := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one m 2)
    (show 0 ≤ x*exp (-(L/2)) by positivity)
  rw [one_pow,one_mul,mul_pow (8*τ),← exp_nat_mul] at g
  have e : exp (↑(2:ℕ)*(L/4))*exp (-(L/2)) = 1 := by
    rw [← exp_add,show (↑(2:ℕ):ℝ)*(L/4)+ -(L/2)=0 by push_cast; ring,exp_zero]
  linarith only [j,g,congrArg (fun z => 64*τ^2*x*z) e,sq_nonneg x,
    mul_nonneg t.le (sq_nonneg (J x))]

theorem control_small (hq : q ∈ Set.Ioo (0:ℝ) 1) (ha : 0 < α) (u : α ≤ 1-q)
    (_he : 0 ≤ ε) (b : ε ≤ 1/2) (t : 0 < τ) (h : τ ≤ 1/3) (w : 2*ε ≤ τ*α^2) :
    Control q ε (fun x => x^(1/(1+τ))) := by
  have a := hq.1
  have y : α ≤ 1 := by linarith
  have z : ε*q ≤ τ*α*q*((1-ε)*(1-q)) := by
    have d : α/2 ≤ (1-ε)*(1-q) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left d (show 0 ≤ τ*α*q by positivity),
      mul_le_mul_of_nonneg_right w a.le]
  have v (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) (l : α*q ≤ x) :
      ε*q ≤ strength x (1+τ)*((1-ε)*(1-q)) := by
    apply z.trans
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by linarith) (sub_nonneg.mpr hq.2.le))
    rw [strength,add_sub_cancel_left,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ t.le
    exact l.trans (by simpa using rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (show 2-(1+τ) ≤ 1 by linarith))
  exact power_control (by linarith) hq ⟨by linarith,by linarith⟩
    (v q hq (mul_le_of_le_one_left a.le y))
    (v (1-q) ⟨sub_pos.mpr hq.2,by linarith⟩ ((mul_le_of_le_one_right ha.le hq.2.le).trans u))
end Critical.TwoRow
