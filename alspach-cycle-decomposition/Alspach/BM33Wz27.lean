module

public import Alspach.BM33Wz27Block0
public import Alspach.BM33Wz27Block1
public import Alspach.BM33Wz27Block2
public import Alspach.BM33Xz27

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 32000000 in
theorem ht_z27 {t : ℕ} (hn : n = 36 * t + 27) :
    ∀ i < n, ∀ x ∈ L_z27 t, htd n (v_z27 t i) (v_z27 t ((i + 1) % n)) x := by
  intro i hi x hx
  obtain ⟨j, hj, rfl⟩ := mem_L_z27 hx
  by_cases hb0 : j < 18 * t + 13
  · exact ht_z27_block0 hn i hi j hj hb0
  by_cases hb1 : j < 18 * t + 14
  · exact ht_z27_block1 hn i hi j hj (by omega) hb1
  exact ht_z27_block2 hn i hi j hj (by omega)

end BM33
end Alspach
