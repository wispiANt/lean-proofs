module

public import Joined.NodeCyclicFull

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_cyclic_density {n r g marks : ℕ} (hr : 0 < r) (hg : 0 < g)
    (hn : 19*(r*g) ≤ 20*n) (α : ℝ) (ha : 0 ≤ α)
    (hmarks : (marks:ℝ)+r ≤ α*(r*g)) :
    ∃ W : ℕ, (∀ b : ℕ, r ≤ 3*b → marks/b+1 ≤ W) ∧
      max (2*(W:ℝ)/g) ((marks:ℝ)/n) ≤ 6*α := by
  let W := 3*marks/r+1
  refine ⟨W,?_,?_⟩
  · intro b hb
    have h : 0 < b := by omega
    have hi := Nat.div_mul_le_self marks b
    exact Nat.succ_le_succ ((Nat.le_div_iff_mul_le hr).mpr (by
      nlinarith [Nat.mul_le_mul_left (marks/b) hb]))
  · have hn' : 0 < n := by nlinarith
    have hm : W*r ≤ 3*marks+r := by
      unfold W; rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have hm' : (W:ℝ)*r ≤ 3*marks+r := by exact_mod_cast hm
    have hn₀ : (r:ℝ)*g ≤ 2*n := by exact_mod_cast (show r*g ≤ 2*n by omega)
    apply max_le
    · rw [div_le_iff₀ (by positivity)]
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < r)
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hn₀ ha]

end Window.Pairs
