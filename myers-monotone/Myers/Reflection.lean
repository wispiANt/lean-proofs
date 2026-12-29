module

public import Myers.Two

@[expose] public section

namespace Myers
open Finset
variable {n : ℕ} (π : Equiv.Perm (Fin n))

def reflect := π.trans Fin.revPerm

theorem reflect_red (j : ℕ) : tot (Red (reflect π)) j univ = tot (Blue π) j univ := by
  simpa using tot_map (Red (reflect π)) (Blue π) (Function.Embedding.refl _)
    (fun x y => by simp [Red, Blue, reflect, Fin.rev_lt_rev]) j univ

theorem reflect_blue (j : ℕ) : tot (Blue (reflect π)) j univ = tot (Red π) j univ := by
  simpa using tot_map (Blue (reflect π)) (Red π) (Function.Embedding.refl _)
    (fun x y => by simp [Red, Blue, reflect, Fin.rev_lt_rev]) j univ

theorem orient :
    ∃ σ : Equiv.Perm (Fin n), 2 * tot (Red σ) 1 univ ≤ n.choose 2 ∧
      monoCount σ 4 = monoCount π 4 := by
  have h := mono_eq π 1 (by decide)
  rw [lower_one, F] at h
  simp [mono, Nat.mod_one] at h
  by_cases h0 : 2 * tot (Red π) 1 univ ≤ n.choose 2
  · exact ⟨π,h0,rfl⟩
  refine ⟨reflect π, by rw [reflect_red]; omega, ?_⟩
  rw [← mono_eq _ 3 (by decide), ← mono_eq π 3 (by decide), mono, mono,
    reflect_red, reflect_blue, add_comm]
end Myers
