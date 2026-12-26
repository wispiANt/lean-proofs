module
public import KarpSipser
@[expose] public section
open Finset Filter Topology
open scoped Classical

-- Expand the Bernoulli measure and require equality for every complete run.
theorem rawCheck (c : ℝ) (hc : 0 ≤ c) (hc' : c ≠ Real.exp 1) :
    Tendsto (fun n : ℕ =>
      ∑ s : Finset (Fin n × Fin n),
        if (∀ (H : Fin n → Fin n → Prop) (k : ℕ),
          KS.Peels (fun i j => (i,j) ∈ s) H k → KS.Terminal H →
          KS.nu (fun i j => (i,j) ∈ s) +
            max (KS.isolates H k) (KS.isolates (fun v u => H u v) k) = n)
        then (min 1 (c/n)) ^ s.card *
          (1 - min 1 (c/n)) ^ (n*n - s.card)
        else 0) atTop (𝓝 1) :=
  by
    apply (KarpSipser.exact_matching c hc hc').congr'
    apply Eventually.of_forall
    intro n
    unfold KarpSipser.probability
    apply sum_congr rfl
    intro s _
    by_cases test : KarpSipser.Attains (fun i j => (i,j) ∈ s)
    · rw [ite_eq_left test]
      exact (ite_eq_left test).symm
    · rw [ite_eq_right test]
      exact (ite_eq_right test).symm

#print axioms rawCheck
#print axioms KS.terminal_exists
#print axioms KS.confluence
#print axioms KarpSipser.prescribed_edges
#print axioms KarpSipser.normalized
#print axioms KarpSipser.exact_matching_canonical
#print axioms KarpSipser.exact_matching
