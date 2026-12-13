module

public import Alspach.BM33Xz9

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 16000000 in
theorem sub_z9 {t : ℕ} (hn : n = 36 * t + 9) (ht : 1 ≤ t) :
    ∀ i < n, s(((v_z9 t i : ℕ) : ZMod n), ((v_z9 t ((i + 1) % n) : ℕ) : ZMod n)) ∈
      circulant n {1, 2, 4} := by
  intro i hi
  apply edge124 (by omega)
  rw [succ_mod_eq hi]
  have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  unfold v_z9
  rcases h3 with h3 | h3 | h3 <;>
    (split_ifs <;> first
       | (left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; right; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)))

end BM33
end Alspach
