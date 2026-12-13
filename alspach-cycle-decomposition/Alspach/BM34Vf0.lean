module

public import Alspach.BM34Vf0Block0
public import Alspach.BM34Vf0Block1
public import Alspach.BM34Vf0Block2
public import Alspach.BM34Vf0Block3
public import Alspach.BM34Vf0Block4
public import Alspach.BM34Vf0Block5
public import Alspach.BM34Vf0Block6
public import Alspach.BM34Vf0Block7
public import Alspach.BM34Vf0Block8
public import Alspach.BM34Xf0

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 64000000 in
theorem vw_f0 {t : ℕ} (hn : n = 12 * t + 0) (ht : 1 ≤ t) :
    ∀ i < n, ∀ j < n, nd n (p_f0 t i) (p_f0 t ((i + 1) % n)) (q_f0 t j) (q_f0 t ((j + 1) % n)) := by
  intro i hi j hj
  by_cases hb0 : j < 1
  · exact vw_f0_block0 hn ht i j hi hj hb0
  by_cases hb1 : j < (3 * t + 1) - 1
  · exact vw_f0_block1 hn ht i j hi hj (by omega) hb1
  by_cases hb2 : j < 3 * t + 1
  · exact vw_f0_block2 hn ht i j hi hj (by omega) hb2
  by_cases hb3 : j < (6 * t) - 1
  · exact vw_f0_block3 hn ht i j hi hj (by omega) hb3
  by_cases hb4 : j < 6 * t
  · exact vw_f0_block4 hn ht i j hi hj (by omega) hb4
  by_cases hb5 : j < (9 * t) - 1
  · exact vw_f0_block5 hn ht i j hi hj (by omega) hb5
  by_cases hb6 : j < 9 * t
  · exact vw_f0_block6 hn ht i j hi hj (by omega) hb6
  by_cases hb7 : j < n - 1
  · exact vw_f0_block7 hn ht i j hi hj (by omega) hb7
  exact vw_f0_block8 hn ht i j hi hj (by omega)

end BM33
end Alspach
