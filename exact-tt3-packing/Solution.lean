module
public import LargeN.Theorem11
public import LargeN.Sharp
public import LargeN.Statement
public import LargeN.Extremal

@[expose] public section
open Finset
namespace LargeN
/-- Yuster's Conjecture 1.1 for all sufficiently large orders. -/
theorem yuster_exact : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (∀ adj : Fin n → Fin n → Prop, IsTournament adj →
      ∃ P, IsPacking adj P ∧ ⌈(n : ℝ) * (n - 3) / 6⌉ ≤ (#P : ℤ)) ∧
    ∃ adj : Fin n → Fin n → Prop, IsTournament adj ∧
      ∀ P, IsPacking adj P → (#P : ℤ) ≤ ⌈(n : ℝ) * (n - 3) / 6⌉ := by
  obtain ⟨n₀,h⟩ := yuster_large
  refine ⟨n₀, fun n hn => ⟨?_, @cyclicThirds n, cyclicThirds_tour n, ?_⟩⟩
  · intro adj ht
    obtain ⟨P,t,d,b⟩ := h n hn adj ht.1 ht.2
    exact ⟨P, ⟨t,d⟩, b⟩
  · exact fun P hp => cyclicThirds_bound P hp.1 hp.2

end LargeN
