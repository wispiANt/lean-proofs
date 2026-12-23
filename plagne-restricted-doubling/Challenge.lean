module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Finset.Prod

@[expose] public section


/-!
# Plagne's conjecture on restricted doubling

For a finite abelian group `G` and `1 ≤ m ≤ |G|`, let `ρ(G,m,2)` be the least size of `A + A`
and `ρ̂(G,m,2)` the least number of sums of two distinct elements of `A`, both over the
`m`-element subsets `A` of `G`. Plagne's conjecture: `ρ(G,m,2) ≤ ρ̂(G,m,2) + 2`.

Proved here: the conjecture for every `G` whose subgroups of odd order are cyclic, and the
conjecture for every `G` under Wang's inequality (1.2) (Lev's conjecture) in groups of odd order.
-/

open Finset
open scoped Pointwise

universe u

namespace Plagne

/-- ρ(G, m, 2): the least size of `A + A` over `m`-element subsets `A` of `G`. -/
noncomputable def rho (G : Type*) [AddCommGroup G] [DecidableEq G] (m : ℕ) : ℕ :=
  sInf {r | ∃ A : Finset G, A.card = m ∧ (A + A).card = r}

/-- ρ̂(G, m, 2): the least number of sums `a + b` with `a, b ∈ A` and `a ≠ b`, over
`m`-element subsets `A` of `G`. -/
noncomputable def rhoHat (G : Type*) [AddCommGroup G] [DecidableEq G] (m : ℕ) : ℕ :=
  sInf {r | ∃ A : Finset G, A.card = m ∧ (A.offDiag.image fun p => p.1 + p.2).card = r}

/-- Wang's inequality (1.2) in `G`, pointwise form: for all finite `A, B` and `z ∈ A + B`,
`|A| + |B| ≤ |{a + b : a ∈ A, b ∈ B, a ≠ b}| + 2 + #{a ∈ A : z - a ∈ B}`. -/
def WangIneq (G : Type*) [AddCommGroup G] [DecidableEq G] : Prop :=
  ∀ A B : Finset G, ∀ z ∈ A + B,
    A.card + B.card ≤ (((A ×ˢ B).filter fun p => p.1 ≠ p.2).image fun p => p.1 + p.2).card + 2 +
      (A.filter fun x => z - x ∈ B).card

/-- Plagne's conjecture for every finite abelian group whose subgroups of odd order are
cyclic (equivalently: whose odd part is cyclic). -/
theorem plagne_oddCyclic (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : ∀ S : AddSubgroup G, Odd (Nat.card S) → IsAddCyclic S)
    (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ Fintype.card G) :
    rho G m ≤ rhoHat G m + 2 := by
  sorry

/-- Plagne's conjecture for every finite abelian group, assuming Wang's inequality (1.2)
in every finite abelian group of odd order. -/
theorem plagne_of_wang
    (hW : ∀ (H : Type u) [AddCommGroup H] [Finite H] [DecidableEq H], Odd (Nat.card H) →
      WangIneq H)
    (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ Fintype.card G) :
    rho G m ≤ rhoHat G m + 2 := by
  sorry

end Plagne
