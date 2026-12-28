module

public import Joined.NodeRankContinuity

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_round_residual (b z w : ℤ) (hb : 0 < b) (q δ P C : ℝ)
    (hq : 2 ≤ q) (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (hC : 0 ≤ C) (hsmall : C ≤ δ*P/(20*q))
    (x y : ℝ) (hres : |y-x| ≤ C*((w:ℝ)-z)) (hw : w < z+b)
    (hzlo : (b:ℝ)*δ*P/(4*q) ≤ x) (hzhi : x < (b:ℝ)*δ*P) :
    (b:ℝ)*δ*P/(5*q) ≤ y ∧ y ≤ 2*(b:ℝ)*δ*P := by
  have hcast : (w:ℝ)-z ≤ b := by exact_mod_cast (show w-z ≤ b by omega)
  have hcost := (mul_le_mul_of_nonneg_left hcast hC).trans
    (mul_le_mul_of_nonneg_right hsmall (by exact_mod_cast hb.le))
  have hq' : 0 < q := by linarith
  have hid : (b:ℝ)*δ*P/(4*q) - δ*P/(20*q)*(b:ℝ) = (b:ℝ)*δ*P/(5*q) := by
    field_simp
    ring
  have hupper : δ*P/(20*q)*(b:ℝ) ≤ (b:ℝ)*δ*P := by
    rw [mul_comm (δ*P/(20*q)) (b:ℝ)]
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb.le
    have hdiv : δ*P/(20*q) ≤ δ*P := div_le_self (by positivity) (by linarith)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hdiv hb'
  obtain ⟨hl,hu⟩ := abs_le.mp hres
  exact ⟨by linarith only [hl,hcost,hid,hzlo],by linarith only [hu,hcost,hupper,hzhi]⟩

end Window.Pairs
