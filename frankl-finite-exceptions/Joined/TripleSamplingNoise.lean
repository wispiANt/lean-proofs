module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_sampling_noise (D P L φ V B : ℝ)
    (hP : 1 ≤ P) (hD : P ≤ D) (hφ : 0 ≤ φ) (hφ₁ : φ ≤ 8)
    (hV : 0 ≤ V) (hv : φ*V/P^2 ≤ B) :
    (φ/P^2)^2*(4*V*L^2+80644*Real.exp 4*(V^2+V*L^2)/D^2) ≤
      (32*B*L^2 + 80644*Real.exp 4*(B^2+8*B*L^2))/P^2 := by
  have hp : 0 < P := by linarith
  have hd : 0 < D := by linarith
  have hb : φ*V ≤ B*P^2 := (div_le_iff₀ (by positivity)).mp hv
  have hx : φ^2*V ≤ 8*B*P^2 := by
    rw [sq,mul_assoc,mul_assoc]
    exact mul_le_mul hφ₁ hb (by positivity) (by norm_num)
  have hy : φ^2*V^2/D^2 ≤ B^2*P^2 := by
    rw [← mul_pow,div_le_iff₀ (by positivity)]
    refine (pow_le_pow_left₀ (by positivity) hb 2).trans ?_
    calc
      _ = B^2*P^2*P^2 := by ring
      _ ≤ _ := by gcongr
  have hz : φ^2*V/D^2 ≤ 8*B*P^2 := by
    exact (div_le_self (by positivity) (one_le_pow₀ (by linarith : 1 ≤ D))).trans hx
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (4*(φ^2*V)*L^2 + 80644*Real.exp 4*(φ^2*V^2/D^2+φ^2*V/D^2*L^2))/P^2 := by
      field_simp
    _ ≤ (4*(8*B*P^2)*L^2 + 80644*Real.exp 4*(B^2*P^2+8*B*P^2*L^2))/P^2 := by gcongr
    _ = _ := by field_simp; ring

end Window.Pairs
