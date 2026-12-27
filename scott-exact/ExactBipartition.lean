module

public import ExactProof
public import ExactTrace

@[expose] public section

namespace ExactSplit

/-- Theorem 2 is used only at the requested rank, with the same trace law
on both sides. The numerical discount is part of the hypothesis. -/
theorem exact_rank {r : ℕ} (hr : 4 ≤ r) (input : EqualTrace r) : AtRank r :=
  reduction r hr (empirical input) (noise_done r hr) (higher_done r hr)

/-- Finite-exception form of Scott's Conjecture 4.4 in ranks at least four,
conditional on the equal short-trace theorem. -/
theorem exact_bipartition (input : ∀ r, 4 ≤ r → EqualTrace r) : Statement :=
  fun r hr => exact_rank hr (input r hr)

end ExactSplit
