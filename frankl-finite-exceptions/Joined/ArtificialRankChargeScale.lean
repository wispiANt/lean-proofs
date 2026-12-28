module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem artificial_rank_charge_scale (b q C B δ e m : ℝ) (J : ℕ)
    (hq : 1 ≤ q) (hb : q ≤ b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hc : m/b ≤ C*q^2*B/(δ^2*b^(J+3)) + e*(q/b)^3) :
    b^2*m ≤ q^3*(C*B/(δ^2*q^(J+1))+e) := by
  have hq' : 0 < q := by linarith
  have hb' : 0 < b := by linarith
  have he : C*q^2*B/(δ^2*b^J) ≤ C*q^2*B/(δ^2*q^J) := by
    by_cases hδ : δ = 0
    · simp [hδ]
    gcongr
  calc
    _ = b^3*(m/b) := by field_simp
    _ ≤ b^3*(C*q^2*B/(δ^2*b^(J+3)) + e*(q/b)^3) := by gcongr
    _ = C*q^2*B/(δ^2*b^J) + q^3*e := by
      rw [pow_add,← mul_assoc (δ^2),mul_add] <;> field_simp <;> ring
    _ ≤ C*q^2*B/(δ^2*q^J) + q^3*e := by gcongr
    _ = _ := by rw [pow_succ q J]; field_simp <;> ring

end Window.Pairs
