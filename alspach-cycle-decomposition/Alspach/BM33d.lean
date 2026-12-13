module

public import Alspach.BM33a

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 8000000 in
theorem c18_ht2 {s r n1 n2 o2 o3 k : ℕ} (hk : n = 3 * k) (hn : n = 18 * s + r)
    (hc : (r = 3 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s ∧ o2 = 6 ∧ o3 = 3 ∧ 1 ≤ s) ∨
      (r = 6 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s + 3 ∧ o2 = 3 ∧ o3 = 6 ∧ 1 ≤ s) ∨
      (r = 12 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 3 ∧ o2 = 6 ∧ o3 = 3) ∨
      (r = 15 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 6 ∧ o2 = 3 ∧ o3 = 6)) :
    ∀ i < n, ∀ j < k, htd n (vb n1 n2 o2 o3 i) (vb n1 n2 o2 o3 ((i + 1) % n))
      (3 * j + 2, 3 * j + 4, 3 * j + 6) := by
  intro i hi j hj
  rw [succ_mod_eq hi]
  unfold vb
  dsimp only [htd, nd, cg]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;>
    (rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
      rcases hx with hx | hx | hx <;>
      rcases hy with hy | hy | hy <;> omega)

end BM33
end Alspach
