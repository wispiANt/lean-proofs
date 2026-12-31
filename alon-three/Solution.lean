module

public import AlonThree

public section

theorem AlonThree.counterexample (c : ℝ) (hc : c < 1 / 2) :
    ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n), G.chromaticNumber = 3 ∧
        c * n < (G.indepNum : ℝ) ∧
        ∀ P : Finset (Fin n),
          (∀ I : Finset (Fin n), G.IsNIndepSet G.indepNum I → (P ∩ I).Nonempty) →
          β * n ≤ (P.card : ℝ) := by
  exact AlonThree.of_construction c (AlonThree.Plan.from_descent AlonThree.Plan.uniform c hc)
