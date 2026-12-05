module

public import SidonChar3

public section

/-!
# Proved solution

Comparator checks that the declarations below have exactly the statements of their
counterparts in `Challenge.lean` and use only the permitted axioms. The proof is
`SidonChar3.Proof.missing_add_subgroup` in `SidonChar3/Basic.lean`.
-/

namespace SidonChar3

open Pointwise

/-- **Missing differences in characteristic 3.** Let `V` be a finite vector space over `𝔽₃` with
`|V| = n²`, and `S ⊆ V` a Sidon set with `|S| = n`. Then `0` together with the nonzero vectors
that are not differences of two elements of `S` form an additive subgroup of `V`. -/
theorem missing_add_subgroup {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V]
    [DecidableEq V] (n : ℕ) (hV : Fintype.card V = n ^ 2) (S : Finset V) (hS : S.card = n)
    (hsid : IsSidon S) :
    ∃ H : AddSubgroup V, (H : Set V) = {v | v = 0 ∨ v ∉ (S : Set V) - (S : Set V)} :=
  Proof.missing_add_subgroup n hV S hS hsid

end SidonChar3
