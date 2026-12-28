module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem designation_rate_bound (m n k Z W b E R B : ℝ)
    (hm : 0 < m) (hn : 0 ≤ n) (hk : 0 ≤ k) (hd : 2*(n+k) ≤ m)
    (hz : 0 ≤ Z) (hw : 0 ≤ W) (hb : 0 < b) (he : 0 < E) (hr : 0 ≤ R)
    (hv : (n+k)/m*Z^2 ≤ B) (hy : n/m*Z*W ≤ B) :
    4*(n/((m-n+1)*(b/E)))*E*Z*(W+R*Z) ≤ (8*E^2/b*(1+R))*B ∧
    k/(m-n)*Z^2 ≤ 2*B ∧ k/(m-n) ∈ Set.Icc (0:ℝ) 1 := by
  have h : 0 < m-n := by linarith
  have hn' : n/(m-n+1) ≤ 2*(n/m) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by linarith) hm).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd hn,mul_nonneg hk hn]
  have hk' : k/(m-n) ≤ 2*((n+k)/m) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ h hm).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd hk,mul_nonneg hn h.le]
  refine ⟨?_,?_,div_nonneg hk h.le,(div_le_one h).mpr (by linarith)⟩
  · have hnz : n/m*Z^2 ≤ B := le_trans (by gcongr; linarith) hv
    calc
      _ = (4*E^2/b)*(n/(m-n+1))*Z*(W+R*Z) := by field_simp
      _ ≤ (4*E^2/b)*(2*(n/m))*Z*(W+R*Z) := by gcongr
      _ ≤ _ := by linear_combination (8*E^2/b)*hy + (8*E^2/b*R)*hnz
  · exact (mul_le_mul_of_nonneg_right hk' (sq_nonneg Z)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv (by norm_num))

end Window.Pairs
