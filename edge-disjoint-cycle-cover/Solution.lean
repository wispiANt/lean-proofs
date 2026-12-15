module

public import LPY

public section

/-!
# Proved solution

Comparator checks that the declarations below have exactly the statements of their
counterparts in `Challenge.lean` and use only the permitted axioms. The proofs are in
`LPY/Example.lean` (the 12-vertex strongly connected example) and `LPY/Family.lean`
(the family for every `k ≥ 3` and `n ≥ 11`).
-/

namespace LPY

theorem not_conjecture92 : ¬ Conjecture92 :=
  not_conjecture92_proof

theorem strongly_connected_counterexample :
    ∃ G : Digraph 12, StronglyConnected G ∧ (∀ v, 12 ≤ 3 * semiDegree G v) ∧
      ∀ cs : List (Cycle G), ¬ Covers cs :=
  strongly_connected_counterexample_proof

theorem counterexample_family (k n : ℕ) (hk : 3 ≤ k) (hn : 11 ≤ n) :
    ∃ G : Digraph n, (∀ v, n ≤ k * semiDegree G v) ∧
      ∀ cs : List (Cycle G), ¬ Covers cs :=
  counterexample_family_proof k n hk hn

end LPY
