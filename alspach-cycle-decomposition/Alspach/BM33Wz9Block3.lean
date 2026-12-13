module

public import Alspach.BM33Xz9

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 24000000 in
theorem ht_z9_block3 {t : ℕ} (hn : n = 36 * t + 9) (ht : 1 ≤ t) (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < 24 * t + 6) (hlo : 18 * t + 2 ≤ j) (hup : j < 18 * t + 7) : htd n (v_z9 t i) (v_z9 t ((i + 1) % n)) (ga_z9 t j, gb_z9 t j, gc_z9 t j) := by
  rw [succ_mod_eq hi]
  simp (disch := omega) only [ga_z9, gb_z9, gc_z9]
  unfold v_z9
  dsimp only [htd, nd, cg]
  split_ifs <;> (first | (exfalso; omega) | refine ⟨?_, ?_, ?_⟩) <;> omega

end BM33
end Alspach
