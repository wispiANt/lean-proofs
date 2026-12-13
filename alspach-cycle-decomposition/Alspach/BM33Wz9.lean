module

public import Alspach.BM33Wz9Block0
public import Alspach.BM33Wz9Block1
public import Alspach.BM33Wz9Block2
public import Alspach.BM33Wz9Block3
public import Alspach.BM33Wz9Block4
public import Alspach.BM33Xz9

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 32000000 in
theorem ht_z9 {t : ℕ} (hn : n = 36 * t + 9) (ht : 1 ≤ t) :
    ∀ i < n, ∀ x ∈ L_z9 t, htd n (v_z9 t i) (v_z9 t ((i + 1) % n)) x := by
  intro i hi x hx
  obtain ⟨j, hj, rfl⟩ := mem_L_z9 hx
  by_cases hb0 : j < 6
  · exact ht_z9_block0 hn ht i hi j hj hb0
  by_cases hb1 : j < 18 * t + 1
  · exact ht_z9_block1 hn ht i hi j hj (by omega) hb1
  by_cases hb2 : j < 18 * t + 2
  · exact ht_z9_block2 hn ht i hi j hj (by omega) hb2
  by_cases hb3 : j < 18 * t + 7
  · exact ht_z9_block3 hn ht i hi j hj (by omega) hb3
  exact ht_z9_block4 hn ht i hi j hj (by omega)

end BM33
end Alspach
