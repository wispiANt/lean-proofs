module

public import Alspach.BM33Xz27

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 24000000 in
theorem ht_z27_block1 {t : ℕ} (hn : n = 36 * t + 27) (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < 24 * t + 18) (hlo : 18 * t + 13 ≤ j) (hup : j < 18 * t + 14) : htd n (v_z27 t i) (v_z27 t ((i + 1) % n)) (ga_z27 t j, gb_z27 t j, gc_z27 t j) := by
  rw [succ_mod_eq hi]
  simp (disch := omega) only [ga_z27, gb_z27, gc_z27]
  unfold v_z27
  dsimp only [htd, nd, cg]
  split_ifs <;> (first | (exfalso; omega) | refine ⟨?_, ?_, ?_⟩) <;> omega

end BM33
end Alspach
