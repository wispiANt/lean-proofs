module

public import Joined.NodeRankBounds

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_offset_control {K g b L m N k l : ℕ} (i : ℤ)
    (hi : i ∈ Icc (-(L:ℤ)) L) (hk : k ≤ K+L) (hl : l ≤ g+L)
    (X Y C s R : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hR : ((K+L:ℕ):ℝ)/m*X + ((g+L:ℕ):ℝ)/N*Y ≤ R)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hL : s*L*(2*C) ≤ 1) (hb : 0 < b) :
    (k:ℝ)/m*X+(l:ℝ)/N*Y ≤ R ∧ |s*(i:ℝ)| * (2*C) ≤ 1 ∧
      ((b*k:ℕ):ℝ)/m*X+((b*l:ℕ):ℝ)/N*Y ≤ b*R := by
  have h : (k:ℝ)/m*X+(l:ℝ)/N*Y ≤ R := by
    refine le_trans ?_ hR
    gcongr
  refine ⟨h,?_,?_⟩
  · obtain ⟨ha,hb'⟩ := mem_Icc.mp hi
    have hi' : |(i:ℝ)| ≤ L := abs_le.mpr ⟨by exact_mod_cast ha,by exact_mod_cast hb'⟩
    rw [abs_mul,abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' hs) (by positivity)).trans hL
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b))
    push_cast;ring

end Window.Pairs
