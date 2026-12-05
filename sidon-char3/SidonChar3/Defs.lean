module

public import Mathlib

@[expose] public section

/-!
# Sidon sets

The definition of `Challenge.lean`, repeated for the proof.
-/

namespace SidonChar3

/-- `S` is a Sidon set: a nonzero difference `a - b` of two elements of `S` determines `a` and
`b`. Equivalently, all sums `a + b` with `a, b ∈ S` are distinct up to the order of `a` and `b`. -/
def IsSidon {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a - b = c - d → a = c ∧ b = d

end SidonChar3
