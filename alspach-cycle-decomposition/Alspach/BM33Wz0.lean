module

public import Alspach.BM33Xz0

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 32000000 in
theorem ht_z0 {t : ℕ} (hn : n = 36 * t + 0) (ht : 1 ≤ t) :
    ∀ i < n, ∀ x ∈ L_z0 t, htd n (v_z0 t i) (v_z0 t ((i + 1) % n)) x := by
  intro i hi x hx
  obtain ⟨j, hj, rfl⟩ := mem_L_z0 hx
  rw [succ_mod_eq hi]
  unfold v_z0 ga_z0 gb_z0 gc_z0
  dsimp only [htd, nd, cg]
  refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))

end BM33
end Alspach
