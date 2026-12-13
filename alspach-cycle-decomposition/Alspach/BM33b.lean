module

public import Alspach.BM33a

@[expose] public section

namespace Alspach
namespace BM33

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 4000000 in
theorem c18_lt {s r n1 n2 o2 o3 k : ℕ} (hk : n = 3 * k) (hn : n = 18 * s + r)
    (hc : (r = 3 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s ∧ o2 = 6 ∧ o3 = 3 ∧ 1 ≤ s) ∨
      (r = 6 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s + 3 ∧ o2 = 3 ∧ o3 = 6 ∧ 1 ≤ s) ∨
      (r = 12 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 3 ∧ o2 = 6 ∧ o3 = 3) ∨
      (r = 15 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 6 ∧ o2 = 3 ∧ o3 = 6)) :
    ∀ i < n, vb n1 n2 o2 o3 i < 2 * n := by
  intro i hi
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hs⟩ | ⟨rfl, rfl, rfl, rfl, rfl, hs⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    (unfold vb; split_ifs <;> omega)

set_option maxHeartbeats 4000000 in
theorem c18_inj {s r n1 n2 o2 o3 k : ℕ} (hk : n = 3 * k) (hn : n = 18 * s + r)
    (hc : (r = 3 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s ∧ o2 = 6 ∧ o3 = 3 ∧ 1 ≤ s) ∨
      (r = 6 ∧ n1 = 6 * s + 3 ∧ n2 = 6 * s + 3 ∧ o2 = 3 ∧ o3 = 6 ∧ 1 ≤ s) ∨
      (r = 12 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 3 ∧ o2 = 6 ∧ o3 = 3) ∨
      (r = 15 ∧ n1 = 6 * s + 6 ∧ n2 = 6 * s + 6 ∧ o2 = 3 ∧ o3 = 6)) :
    ∀ i < n, ∀ j < n, cg n (vb n1 n2 o2 o3 i) (vb n1 n2 o2 o3 j) → i = j := by
  intro i hi j hj h
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hs⟩ | ⟨rfl, rfl, rfl, rfl, rfl, hs⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    (unfold vb at h; dsimp only [cg] at h
     rcases h with h | h | h <;> split_ifs at h <;> omega)

end BM33
end Alspach
