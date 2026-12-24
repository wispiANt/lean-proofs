module

public import LargeN.Theorem21
public import LargeN.Theorem22
public import LargeN.TheoremT
public import LargeN.Main
public import LargeN.Final

@[expose] public section

/-! # Theorem 1.1 -/

namespace LargeN

/-- Theorem 2.2. -/
theorem nearCyclic : Near := near_of_T theoremT

/-- Theorem 1.1: every tournament on `n ≥ n₀` vertices has at least `⌈n(n-3)/6⌉` arc-disjoint
transitive triples. -/
theorem yuster_large : YusterLarge := yuster_of (main_of_far_near far nearCyclic)

end LargeN
