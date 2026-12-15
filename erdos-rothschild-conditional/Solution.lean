module

public import ErdosRothschild

public section

/-!
# Proved solution

Comparator checks that the declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proof is in `ErdosRothschild.Main`.
-/

namespace ErdosRothschild

/-- **Conjecture 1.14 for every `k ≥ 3`, conditional on Theorem 5.2 and Theorem 2.12
("furthermore" part) at every `k = r + 1 ≥ 3`.** -/
theorem conjecture_1_14_conditional (H : ∀ r : ℕ, 2 ≤ r → Hyp52 r ∧ Hyp212 r) : Conj114 :=
  Main.conj114_conditional H

end ErdosRothschild
