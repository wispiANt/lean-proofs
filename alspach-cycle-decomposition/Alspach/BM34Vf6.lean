module

public import Alspach.BM34Vf6Block0
public import Alspach.BM34Vf6Block1
public import Alspach.BM34Vf6Block2
public import Alspach.BM34Vf6Block3
public import Alspach.BM34Vf6Block4
public import Alspach.BM34Vf6Block5
public import Alspach.BM34Vf6Block6
public import Alspach.BM34Vf6Block7
public import Alspach.BM34Vf6Block8
public import Alspach.BM34Xf6

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 64000000 in
theorem vw_f6 {t : ℕ} (hn : n = 12 * t + 6) (ht : 1 ≤ t) :
    ∀ i < n, ∀ j < n, nd n (p_f6 t i) (p_f6 t ((i + 1) % n)) (q_f6 t j) (q_f6 t ((j + 1) % n)) := by
  intro i hi j hj
  by_cases hb0 : j < 1
  · exact vw_f6_block0 hn ht i j hi hj hb0
  by_cases hb1 : j < (3 * t + 2) - 1
  · exact vw_f6_block1 hn ht i j hi hj (by omega) hb1
  by_cases hb2 : j < 3 * t + 2
  · exact vw_f6_block2 hn ht i j hi hj (by omega) hb2
  by_cases hb3 : j < (6 * t + 3) - 1
  · exact vw_f6_block3 hn ht i j hi hj (by omega) hb3
  by_cases hb4 : j < 6 * t + 3
  · exact vw_f6_block4 hn ht i j hi hj (by omega) hb4
  by_cases hb5 : j < (9 * t + 4) - 1
  · exact vw_f6_block5 hn ht i j hi hj (by omega) hb5
  by_cases hb6 : j < 9 * t + 4
  · exact vw_f6_block6 hn ht i j hi hj (by omega) hb6
  by_cases hb7 : j < n - 1
  · exact vw_f6_block7 hn ht i j hi hj (by omega) hb7
  exact vw_f6_block8 hn ht i j hi hj (by omega)

end BM33
end Alspach
