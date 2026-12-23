module

public import Plagne.WangBridge

@[expose] public section


/-! # Plagne's conjecture: final statements -/

open Finset
open scoped Pointwise

namespace Plagne

/-- ρ(G, m, 2): the least size of `A + A` over `m`-element subsets `A` of `G`. -/
noncomputable def rho (G : Type*) [AddCommGroup G] [DecidableEq G] (m : ℕ) : ℕ :=
  sInf {r | ∃ A : Finset G, A.card = m ∧ (A + A).card = r}

/-- ρ̂(G, m, 2): the least number of sums `a + b` with `a, b ∈ A` and `a ≠ b`, over
`m`-element subsets `A` of `G`. -/
noncomputable def rhoHat (G : Type*) [AddCommGroup G] [DecidableEq G] (m : ℕ) : ℕ :=
  sInf {r | ∃ A : Finset G, A.card = m ∧ (A.offDiag.image fun p => p.1 + p.2).card = r}

/-- Plagne's conjecture `ρ(G,m,2) ≤ ρ̂(G,m,2) + 2` for every finite abelian group whose
subgroups of odd order are cyclic (equivalently: whose odd part is cyclic). -/
theorem plagne_oddCyclic (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : ∀ S : AddSubgroup G, Odd (Nat.card S) → IsAddCyclic S)
    (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ Fintype.card G) :
    rho G m ≤ rhoHat G m + 2 :=
  plagne_oddCyclic_sInf G hodd m h1 h2

/-- Plagne's conjecture for every finite abelian group, assuming Wang's inequality (1.2)
(Lev's conjecture) in every finite abelian group of odd order. -/
theorem plagne_of_wang
    (hW : ∀ (H : Type u) [AddCommGroup H] [Finite H] [DecidableEq H], Odd (Nat.card H) →
      WangIneq H)
    (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ Fintype.card G) :
    rho G m ≤ rhoHat G m + 2 :=
  plagne_of_wang_sInf hW G m h1 h2

end Plagne
