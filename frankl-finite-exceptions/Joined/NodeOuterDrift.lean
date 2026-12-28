module

public import Joined.NodeRemainderTail

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_outer_drift (b i P U a d x w y z s : ℝ)
    (hb : 20 ≤ b) (hi : P ≤ |i|) (hP : 0 ≤ P)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : |d-a| *U ≤ P)
    (hw : |w| ≤ U) (hx : |x+w-i| ≤ 5*P)
    (hy : |x+y+(w+z)-b*i| ≤ b*P/8) (hs : 0 ≤ s) :
    s*(b*i^2/2) ≤ s*i*(y+a*x+(z+d*w)) := by
  have he : |(a-1)*(x+w)| ≤ 6*|i| := by
    have h : |x+w| ≤ 5*P+|i| := by
      simpa using (abs_add_le (x+w-i) i).trans (add_le_add hx le_rfl)
    rw [abs_mul]
    have h' : |a-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    exact (mul_le_mul_of_nonneg_right h' (abs_nonneg _)).trans (by linarith)
  have hf : |(d-a)*w| ≤ P := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans hd
  have hg : |y+a*x+(z+d*w)-b*i| ≤ b*|i|/2 := by
    rw [show y+a*x+(z+d*w)-b*i = (x+y+(w+z)-b*i)+(a-1)*(x+w)+(d-a)*w by ring]
    refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
      (add_le_add hy he)) hf).trans ?_)
    nlinarith
  have hh := neg_le_abs (i*(y+a*x+(z+d*w)-b*i))
  rw [abs_mul] at hh
  have hj := hh.trans (mul_le_mul_of_nonneg_left hg (abs_nonneg i))
  rw [show |i| *(b*|i|/2) = b*i^2/2 by rw [← sq_abs i]; ring] at hj
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hs

end Window.Pairs
