module

public import Myers.Supporting
public import Myers.Chains
public import Myers.Kernel

@[expose] public section

namespace Myers
open Finset

def Lower (k : ℕ) : Prop :=
  ∀ {n : ℕ} (π : Equiv.Perm (Fin n)), F k n ≤ monoCount π (k+1)

theorem Lower.lines {k : ℕ} (H : Lower k) (hk : 0 < k)
    {n : ℕ} (π : Equiv.Perm (Fin n)) : Lines (Red π) (Blue π) k := by
  intro W r
  obtain ⟨σ, hs⟩ := exists_mono_perm π W
  change #W * R k r ≤ mono π k W + _
  rw [hs, mono_eq σ k hk]
  exact (lower_iff_lines k _ _ hk).mp (H σ) r

theorem lower_of_lines {k : ℕ} (hk : 0 < k)
    (h : ∀ {n} (π : Equiv.Perm (Fin n)) (r : ℕ),
      n * R k r ≤ mono π k univ + k^2 * w (k+2) r) : Lower k := by
  intro n π
  rw [← mono_eq π k hk, lower_iff_lines k n _ hk]
  exact h π

end Myers
