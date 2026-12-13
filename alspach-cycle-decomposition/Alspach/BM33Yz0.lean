module

public import Alspach.BM33Xz0

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 16000000 in
theorem pw_z0 {t : ℕ} (hn : n = 36 * t + 0) (ht : 1 ≤ t) : (L_z0 t).Pairwise (tdisj n) := by
  refine pw_range (fun i j hij hj => ?_)
  unfold ga_z0 gb_z0 gc_z0
  dsimp only [tdisj, nd, cg]
  split_ifs <;> (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))

end BM33
end Alspach
