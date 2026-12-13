module

public import Alspach.BM34Xf0

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 16000000 in
theorem sub_p_f0 {t : ℕ} (hn : n = 12 * t + 0) (ht : 1 ≤ t) :
    ∀ i < n, s(((p_f0 t i : ℕ) : ZMod n), ((p_f0 t ((i + 1) % n) : ℕ) : ZMod n)) ∈
      circulant n {1, 2, 4} := by
  intro i hi
  apply edge124 (by omega)
  rw [succ_mod_eq hi]
  have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  unfold p_f0
  rcases h3 with h3 | h3 | h3 <;> (split_ifs <;> first
       | (left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; left; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))
       | (right; right; dsimp only [dd]; ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega)))

set_option maxHeartbeats 32000000 in
theorem ht_p_f0 {t : ℕ} (hn : n = 12 * t + 0) (ht : 1 ≤ t) :
    ∀ i < n, ∀ y ∈ S_f0 t, htd n (p_f0 t i) (p_f0 t ((i + 1) % n)) y := by
  intro i hi y hy
  obtain ⟨j, hj, rfl⟩ := mem_S_f0 hy
  rw [succ_mod_eq hi]
  unfold p_f0
  dsimp only [htd, nd, cg]
  refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))

end BM33
end Alspach
