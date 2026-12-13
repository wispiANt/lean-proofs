module

public import Mathlib
public import Alspach

public section

/-!
# Proved solution

Comparator checks that the declarations below have exactly the statements of their
counterparts in `Challenge.lean` and use only the permitted axioms. The proofs are in
`Alspach.Main`.
-/

namespace Alspach

open SimpleGraph

/-- Alspach's problem, odd order: `K_n` (n odd) has a decomposition into cycles of lengths
`m_1, ..., m_t` if and only if `3 ≤ m_i ≤ n` for all `i` and `m_1 + ... + m_t = n(n-1)/2`. -/
theorem alspach_odd (n : ℕ) (hn : Odd n) (ms : List ℕ) :
    (∃ cs : List (List (Fin n)),
        IsCycleDecomp (completeGraph (Fin n)) cs ∧ cs.map List.length = ms) ↔
      ((∀ m ∈ ms, 3 ≤ m ∧ m ≤ n) ∧ ms.sum = n * (n - 1) / 2) :=
  Main.alspach_odd n hn ms

/-- Alspach's problem, even order: `K_n` (n even) has a decomposition into a perfect matching
and cycles of lengths `m_1, ..., m_t` if and only if `3 ≤ m_i ≤ n` for all `i` and
`m_1 + ... + m_t = n(n-2)/2`. -/
theorem alspach_even (n : ℕ) (hn : Even n) (ms : List ℕ) :
    (∃ (I : (completeGraph (Fin n)).Subgraph) (_ : I.IsPerfectMatching)
        (cs : List (List (Fin n))),
        IsCycleDecomp (completeGraph (Fin n) \ I.spanningCoe) cs ∧ cs.map List.length = ms) ↔
      ((∀ m ∈ ms, 3 ≤ m ∧ m ≤ n) ∧ ms.sum = n * (n - 2) / 2) :=
  Main.alspach_even n hn ms

end Alspach
