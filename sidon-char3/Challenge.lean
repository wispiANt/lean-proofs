module

public import Mathlib

@[expose] public section

/-!
# Missing differences of a maximum Sidon set in characteristic 3

A Sidon set `S` in a finite abelian group of order `n²` has at most about `n` elements; when
`|S| = n` it has `n² - n` distinct nonzero differences, so exactly `n - 1` nonzero elements are
missing as differences. This file states that in a vector space over `𝔽₃` those missing
differences, together with `0`, always form a subgroup.

Context: Huang, Tait and Won (*Sidon sets and 2-caps in 𝔽₃ⁿ*, Involve 12 (2019)) showed that the
largest Sidon sets in `𝔽₃^d`, `d` even, have size `3^{d/2}`, and asked (Question 3.7) whether they
are all affinely equivalent. Eberhard and Manners (*The apparent structure of dense Sidon sets*,
Electron. J. Combin. 30 (2023)) conjectured the analogous subgroup property in `𝔽_p²` for primes
`p` (Conjecture 5.3), whose case `p = 3` is immediate; the theorem below extends that case to
every even dimension over `𝔽₃`.
-/

namespace SidonChar3

open Pointwise

/-- `S` is a Sidon set: a nonzero difference `a - b` of two elements of `S` determines `a` and
`b`. Equivalently, all sums `a + b` with `a, b ∈ S` are distinct up to the order of `a` and `b`. -/
def IsSidon {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a - b = c - d → a = c ∧ b = d

/-- **Missing differences in characteristic 3.** Let `V` be a finite vector space over `𝔽₃` with
`|V| = n²`, and `S ⊆ V` a Sidon set with `|S| = n`. Then `0` together with the nonzero vectors
that are not differences of two elements of `S` form an additive subgroup of `V`. -/
theorem missing_add_subgroup {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V]
    [DecidableEq V] (n : ℕ) (hV : Fintype.card V = n ^ 2) (S : Finset V) (hS : S.card = n)
    (hsid : IsSidon S) :
    ∃ H : AddSubgroup V, (H : Set V) = {v | v = 0 ∨ v ∉ (S : Set V) - (S : Set V)} := by
  sorry

end SidonChar3
