module

public import Joined.NodeOuterEstimate

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_sampling_variance {m N k l b : ℕ} (hk : k < m) (hl : l < N)
    (hm : b*k ≤ m) (hn : b*l ≤ N) (hb : 0 < b) (X Y R : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hR : (k:ℝ)/m*X+(l:ℝ)/N*Y ≤ R) :
    let a := ((b*k-k:ℕ):ℝ)/(m-(k:ℝ))
    let f := ((b*l-l:ℕ):ℝ)/(N-(l:ℝ))
    a*X+f*Y ≤ b*R ∧ ((b*k:ℕ):ℝ)/m*X+((b*l:ℕ):ℝ)/N*Y ≤ b*R ∧ (l:ℝ)/N*Y ≤ R := by
  intro a f
  have aux {j n : ℕ} (hj : j < n) (h : b*j ≤ n) :
      ((b*j-j:ℕ):ℝ)/(n-(j:ℝ)) ≤ ((b*j:ℕ):ℝ)/n := by
    have h₁ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hj)) h₁,
      Nat.cast_sub (Nat.le_mul_of_pos_left _ hb)]
    linarith [mul_le_mul_of_nonneg_right (show ((b*j:ℕ):ℝ) ≤ n by exact_mod_cast h)
      (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have h : ((b*k:ℕ):ℝ)/m*X+((b*l:ℕ):ℝ)/N*Y ≤ b*R := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg b))
    push_cast;ring
  exact ⟨(add_le_add (mul_le_mul_of_nonneg_right (aux hk hm) hx)
    (mul_le_mul_of_nonneg_right (aux hl hn) hy)).trans h,h,
    (le_add_of_nonneg_left (by positivity)).trans hR⟩

end Window.Pairs
