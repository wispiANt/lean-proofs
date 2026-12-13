module

public import Alspach.BM34Xf6

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 24000000 in
theorem vw_f6_block4 {t : ℕ} (hn : n = 12 * t + 6) (ht : 1 ≤ t)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hlo : (6 * t + 3) - 1 ≤ j) (hup : j < 6 * t + 3) : nd n (p_f6 t i) (p_f6 t ((i + 1) % n)) (q_f6 t j) (q_f6 t ((j + 1) % n)) := by
  rw [succ_mod_eq hi, succ_mod_eq hj]
  simp (disch := omega) only [q_f6, if_pos, if_neg]
  unfold p_f6
  dsimp only [nd, cg]
  split_ifs <;> omega

end BM33
end Alspach
