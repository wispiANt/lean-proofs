module

public import KSULarge
public import KSUrectStable

@[expose] public section

/-!
# Exact edge and cycle packing in the sparse independent-edge model

Glasgow–Kwan–Sah–Sawhney, arXiv:2303.05435v1 §13.1, ordinary graphs.
A permutation moving along edges has disjoint orbits. A two-element orbit
uses one edge and a longer orbit traces a simple cycle. The same packing
works for all terminal peeling orders.
-/
namespace KarpSipser
open Filter Topology

/-- The maximum number of covered vertices is n minus the final number
of isolates, with high probability for each fixed nonnegative c away from e. -/
theorem exact_coverage (c : ℝ) (hc : 0 ≤ c) (hne : c ≠ Real.exp 1) :
    Tendsto (fun n : ℕ => U.probability n (min 1 (c/n)) KSDouble.Attains) atTop (𝓝 1) := by
  apply U.limit_of_typical hc
  rcases hc.eq_or_lt with h | h
  · subst c
    exact U.typical_zero
  exact Pin.exact_law h hne (U.robust_all h hne)

/-- Explicit witnesses with the literal edge parameter c/n. -/
theorem packing_whp (c : ℝ) (hc : 0 ≤ c) (hne : c ≠ Real.exp 1) :
    Tendsto (fun n : ℕ => U.probability n (c/n) (fun E =>
      ∃ (S : Finset (Fin n)) (σ : Equiv.Perm ↥S),
        (∀ x : ↥S, E x (σ x)) ∧ (∀ x, σ x ≠ x) ∧
        ∀ H k, KSDouble.Peels E H k → KSDouble.Terminal H →
          S.card + KS.isolates H (2*k) = n)) atTop (𝓝 1) := by
  apply (exact_coverage c hc hne).congr'
  filter_upwards [KSRandom.valid hc] with n hn
  rw [min_eq_right hn.2.2.le,U.witness_probability]

#print axioms exact_coverage
#print axioms packing_whp
end KarpSipser
