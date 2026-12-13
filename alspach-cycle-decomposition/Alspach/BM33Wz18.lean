module

public import Alspach.BM33Xz18

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 32000000 in
theorem ht_z18 {t : ℕ} (hn : n = 36 * t + 18) :
    ∀ i < n, ∀ x ∈ L_z18 t, htd n (v_z18 t i) (v_z18 t ((i + 1) % n)) x := by
  intro i hi x hx
  obtain ⟨j, hj, rfl⟩ := mem_L_z18 hx
  rw [succ_mod_eq hi]
  unfold v_z18 ga_z18 gb_z18 gc_z18
  dsimp only [htd, nd, cg]
  refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))

end BM33
end Alspach
