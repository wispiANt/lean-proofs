module
public import KarpSipserOrdinary
@[expose] public section
open Finset Filter Topology
open scoped Classical

/-- Check the graph law, an actual packing, and the isolate accounting
without using the project's probability, packing or isolate definitions. -/
theorem ordinaryCheck (c : ℝ) (hc : 0 ≤ c) (hne : c ≠ Real.exp 1) :
    Tendsto (fun n : ℕ =>
      ∑ s : Finset {a : Fin n × Fin n // a.1 < a.2},
        let E := fun i j => ∃ e ∈ s, e.val = (i,j) ∨ e.val = (j,i)
        if (∃ (S : Finset (Fin n)) (σ : Equiv.Perm ↥S),
            (∀ i : ↥S, E i (σ i)) ∧ (∀ i, σ i ≠ i) ∧
            ∀ H k, KSDouble.Peels E H k →
              (∀ i j, H i j → ∃ w, H i w ∧ w ≠ j) →
              S.card + (n - ((univ.filter (fun i => ∃ j, H i j)).card + 2*k)) = n)
        then (c/n)^s.card * (1-c/n)^(n.choose 2-s.card)
        else 0) atTop (𝓝 1) := by
  have h := KarpSipser.packing_whp c hc hne
  unfold U.probability KS.isolates KS.live at h
  simp only [Fintype.card_fin] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  apply sum_congr rfl
  intro s _
  dsimp only
  apply if_congr
  · unfold U.graph KSDouble.Terminal
    congr! 32
  · rfl
  · rfl

#print axioms ordinaryCheck
#print axioms U.normalized
#print axioms KSDouble.terminal_exists
#print axioms KSDouble.confluence
#print axioms KSDouble.packing_bound
#print axioms KSDouble.packingNumber_eq_nu
#print axioms U.robust_all
#print axioms Pin.large
#print axioms KarpSipser.exact_coverage
#print axioms KarpSipser.packing_whp
