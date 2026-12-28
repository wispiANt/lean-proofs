module

public import Joined.NodePriceDrift

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_relative_drift (H D Y P g L U : ℝ) (hh : 0 ≤ H) (hu : 0 ≤ U) (hl : 0 ≤ L)
    (hp : 0 < P) (hg : P^2 ≤ Y*g)
    (h : 4*H*(4*D+L)*U ≤ P*(P^2/Y)) (hy : 0 < Y) :
    4*H*(4*Y*D*g/P^2+L)*U ≤ P*g := by
  have hg' : 0 < g := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hg) hy.le
  calc
    _ ≤ 4*H*((4*D+L)*(Y*g/P^2))*U := by
      apply mul_le_mul_of_nonneg_right _ hu
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hg hl]
    _ = 4*H*(4*D+L)*U*(Y*g/P^2) := by ring
    _ ≤ P*(P^2/Y)*(Y*g/P^2) := by gcongr
    _ = _ := by field_simp

end Window.Pairs
