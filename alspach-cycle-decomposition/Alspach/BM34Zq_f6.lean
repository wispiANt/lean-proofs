module

public import Alspach.BM34Xf6

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 16000000 in
theorem sub_q_f6 {t : ℕ} (hn : n = 12 * t + 6) (ht : 1 ≤ t) :
    ∀ i < n, s(((q_f6 t i : ℕ) : ZMod n), ((q_f6 t ((i + 1) % n) : ℕ) : ZMod n)) ∈
      circulant n {1, 2, 4} := by
  intro i hi
  apply edge124 (by omega)
  rw [succ_mod_eq hi]
  have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  unfold q_f6
  rcases h3 with h3 | h3 | h3 <;> (split_ifs <;> first
       | (left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; right; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)))

set_option maxHeartbeats 32000000 in
theorem ht_q_f6 {t : ℕ} (hn : n = 12 * t + 6) (ht : 1 ≤ t) :
    ∀ i < n, ∀ y ∈ S_f6 t, htd n (q_f6 t i) (q_f6 t ((i + 1) % n)) y := by
  intro i hi y hy
  obtain ⟨j, hj, rfl⟩ := mem_S_f6 hy
  rw [succ_mod_eq hi]
  unfold q_f6
  dsimp only [htd, nd, cg]
  refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))

end BM33
end Alspach
