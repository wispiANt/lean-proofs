module

public import FixedProof.Definitions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Nonlinear

/-- Absorption of the finite recentering error at the scales in step 19.
The two norms are bounded on the scales `(1 + √h * S + h * S²) / P`
and `S / P`. -/
theorem recentering_budget {P S h A H R : ℝ} (hP : 0 < P) (hS : 1 ≤ S)
    (hh : 0 ≤ h) (small : h * S ≤ 1) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (gap : H ≤ A * (1 + √h * S + h * S ^ 2) / P) (residual : R ≤ A * S / P) :
    P * (H * R + H ^ 2) ≤ 10 * A ^ 2 * (1 + h * S ^ 2) * (S / P) := by
  let B := 1 + h * S ^ 2
  let G := 1 + √h * S + h * S ^ 2
  have S0 : 0 ≤ S := zero_le_one.trans hS
  have Sq : (√h * S) ^ 2 = h * S ^ 2 := by rw [mul_pow, Real.sq_sqrt hh]
  have GB : G ≤ 2 * B := by
    unfold G B
    nlinarith only [sq_nonneg (√h * S - 1 / 2), Sq]
  have BS : B ≤ 2 * S := by
    unfold B
    nlinarith only [hS, mul_le_mul_of_nonneg_right small S0]
  have H4 : H ≤ 4 * (A * S / P) := by
    calc
      _ ≤ A * G / P := gap
      _ ≤ A * (2 * (2 * S)) / P :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (GB.trans (mul_le_mul_of_nonneg_left BS (by norm_num))) hA)
          hP.le
      _ = _ := by ring
  have H2 : H ≤ 2 * A * B / P := by
    refine gap.trans ?_
    calc
      _ ≤ A * (2 * B) / P :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left GB hA) hP.le
      _ = _ := by ring
  calc
    _ = P * (H * (R + H)) := by ring
    _ ≤ P * (H * (5 * (A * S / P))) := by
      apply mul_le_mul_of_nonneg_left _ hP.le
      apply mul_le_mul_of_nonneg_left _ hH
      linarith only [residual, H4]
    _ ≤ P * ((2 * A * B / P) * (5 * (A * S / P))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H2 (by positivity)) hP.le
    _ = _ := by change _ = 10 * A ^ 2 * B * (S / P); field_simp; ring

/-- Absorption of the row-likelihood error at the scales in step 19. -/
theorem likelihood_budget {P S h A L M : ℝ} (hP : 0 < P) (hS : 0 ≤ S)
    (hh : 0 ≤ h) (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (ratio : L ≤ A * h * S) (fourth : M ≤ A * (S / P) ^ 2) :
    P * (L * M) ≤ A ^ 2 * (h * S ^ 2) * (S / P) := by
  calc
    _ ≤ P * ((A * h * S) * (A * (S / P) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ratio fourth hM (by positivity)) hP.le
    _ = _ := by field_simp

/-- The Taylor coefficient of the R62 moment is uniform in the Gaussian
rate on the compact interval. -/
theorem clipping_budget {lam hi C₁ b δ M : ℝ}
    (hlam : 0 ≤ lam) (hhi : lam ≤ hi) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) :
    Curved.cost lam C₁ b * δ * M ≤ Curved.cost hi C₁ b * δ * M := by
  apply mul_le_mul_of_nonneg_right _ hM
  apply mul_le_mul_of_nonneg_right _ hδ
  unfold Curved.cost
  have a : lam / 2 ≤ hi / 2 := by linarith
  have ea : lam / 2 + C₁ ≤ hi / 2 + C₁ := by linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_right a (by positivity)) (Real.exp_le_exp.mpr ea)
    (Real.exp_pos _).le (by have : 0 ≤ hi := hlam.trans hhi; positivity)

end Nonlinear
