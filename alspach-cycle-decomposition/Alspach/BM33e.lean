module

public import Alspach.BM33a

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 4000000 in
theorem c18_sub {s r n1 n2 o2 o3 k : ℕ} (hk : n = 3 * k) (hn : n = 18 * s + r)
    (hc : (r = 3 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s ∧ o2 = 6 ∧ o3 = 3 ∧ 1 ≤ s) ∨
      (r = 6 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s + 3 ∧ o2 = 3 ∧ o3 = 6 ∧ 1 ≤ s) ∨
      (r = 12 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 3 ∧ o2 = 6 ∧ o3 = 3) ∨
      (r = 15 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 6 ∧ o2 = 3 ∧ o3 = 6)) :
    ∀ i < n, s(((vb n1 n2 o2 o3 i : ℕ) : ZMod n),
      ((vb n1 n2 o2 o3 ((i + 1) % n) : ℕ) : ZMod n)) ∈ circulant n {1, 2, 4} := by
  intro i hi
  apply edge124 (by omega)
  rw [succ_mod_eq hi]
  have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3 <;>
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hs⟩ | ⟨rfl, rfl, rfl, rfl, rfl, hs⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    (unfold vb
     split_ifs <;> first
       | (left; dsimp only [dd]; omega)
       | (right; left; dsimp only [dd]; omega)
       | (right; right; dsimp only [dd]; omega))

end BM33
end Alspach
