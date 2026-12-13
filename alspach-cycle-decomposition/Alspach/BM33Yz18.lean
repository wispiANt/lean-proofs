module

public import Alspach.BM33Xz18

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 16000000 in
theorem pw_z18 {t : ℕ} (hn : n = 36 * t + 18) : (L_z18 t).Pairwise (tdisj n) := by
  refine pw_range (fun i j hij hj => ?_)
  unfold ga_z18 gb_z18 gc_z18
  dsimp only [tdisj, nd, cg]
  split_ifs <;> (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp only [false_or, or_false, true_or, or_true, not_false_eq_true, false_and, and_false, true_and, and_true]) <;> omega))

end BM33
end Alspach
