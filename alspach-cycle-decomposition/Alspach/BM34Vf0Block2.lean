module

public import Alspach.BM34Xf0

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 24000000 in
theorem vw_f0_block2 {t : ℕ} (hn : n = 12 * t + 0) (ht : 1 ≤ t)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hlo : (3 * t + 1) - 1 ≤ j) (hup : j < 3 * t + 1) : nd n (p_f0 t i) (p_f0 t ((i + 1) % n)) (q_f0 t j) (q_f0 t ((j + 1) % n)) := by
  rw [succ_mod_eq hi, succ_mod_eq hj]
  simp (disch := omega) only [q_f0, if_pos, if_neg]
  unfold p_f0
  dsimp only [nd, cg]
  split_ifs <;> omega

end BM33
end Alspach
