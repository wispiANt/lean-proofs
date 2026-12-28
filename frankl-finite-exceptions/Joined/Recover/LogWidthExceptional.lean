module

public import Joined.Recover.GaussianTailWidth
public import Joined.Recover.LogWidthAsymptotics

@[expose] public section

open Filter HalfBound
open scoped Topology

namespace Window.Recover

theorem gaussian_tail_polynomial {W Z A : ℝ} (hW : 1 ≤ W) (hZ : 0 ≤ Z)
    (hZ₂ : Z^2 ≤ A*Real.log W) (hDen : 1+Z ≤ W) :
    (Real.exp (-2)*(Real.sqrt (2*Real.pi))⁻¹)*W^(-(A/2+1)) ≤ Phi (-Z) := by
  let c := Real.exp (-2)*(Real.sqrt (2*Real.pi))⁻¹
  have hWp : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hz : 0 < 1+Z := by linarith only [hZ]
  have hc : 0 ≤ c := by positivity
  have hExp : W^(-(A/2)) ≤ Real.exp (-(-Z)^2/2) := by
    rw [Real.rpow_def_of_pos hWp]
    exact Real.exp_le_exp.mpr (by nlinarith only [hZ₂])
  have hDen' : W⁻¹ ≤ (1+Z)⁻¹ := inv_anti₀ hz hDen
  have he : c*W^(-(A/2+1)) = c*(W^(-(A/2))*W⁻¹) := by
    rw [show -(A/2+1) = -(A/2)+(-1) by ring,Real.rpow_add hWp,Real.rpow_neg_one]
  rw [he]
  have h := mul_le_mul hExp hDen' (by positivity : 0 ≤ W⁻¹) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left h hc).trans ?_
  have hl := gaussian_tail_lower hZ
  rw [HalfBound.phi_eq] at hl
  exact (show c*(Real.exp (-(-Z)^2/2)*(1+Z)⁻¹) =
    Real.exp (-2)*((Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(-Z)^2/2))/(1+Z) by
      dsimp [c]
      ring).le.trans hl

/-- C0 exp(-x) is at most W⁻³ times the Gaussian benchmark at the logarithmic
choice of x. The exponent may depend on the bound for Z²/log W. -/
theorem log_width_exceptional_budget {W Z A C : ℝ}
    (hW : 1 ≤ W) (hZ : 0 ≤ Z) (hZ₂ : Z^2 ≤ A*Real.log W) (hDen : 1+Z ≤ W)
    (hC : C ≤ (Real.exp (-2)*(Real.sqrt (2*Real.pi))⁻¹)*W) :
    C*Real.exp (-(A/2+5)*Real.log W) ≤ W^(-3 : ℝ)*Phi (-Z) := by
  let c := Real.exp (-2)*(Real.sqrt (2*Real.pi))⁻¹
  have hWp : 0 < W := zero_lt_one.trans_le hW
  rw [mul_comm (-(A/2+5)),← Real.rpow_def_of_pos hWp]
  refine (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hWp.le _)).trans ?_
  calc
    c*W*W^(-(A/2+5)) = c*(W^(1 : ℝ)*W^(-(A/2+5))) := by rw [Real.rpow_one]; ring
    _ = c*W^(1+(-(A/2+5))) := by rw [← Real.rpow_add hWp]
    _ = c*W^((-3)+(-(A/2+1))) := by congr 2 <;> ring
    _ = W^(-3 : ℝ)*(c*W^(-(A/2+1))) := by rw [Real.rpow_add hWp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_tail_polynomial hW hZ hZ₂ hDen)
      (Real.rpow_nonneg hWp.le _)

end Window.Recover
