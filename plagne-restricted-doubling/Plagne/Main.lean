module

public import Plagne.Reduction
public import Plagne.Construction

@[expose] public section


/-! # Plagne's conjecture: statements with `ρ` and `ρ̂` -/

open Finset
open scoped Pointwise

namespace Plagne

universe w

lemma rs_eq_offDiag {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    rs A = A.offDiag.image fun p => p.1 + p.2 := by
  ext z
  rw [mem_rs, mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, ne, rfl⟩; exact ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, ne⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    obtain ⟨hx, hy, ne⟩ := mem_offDiag.mp h
    exact ⟨x, hx, y, hy, ne, rfl⟩

/-- From `P G` to the comparison of the two minima. -/
theorem rho_le_of_P (G : Type w) [AddCommGroup G] [Fintype G] [DecidableEq G] (hP : P G)
    (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ Fintype.card G) :
    sInf {r | ∃ A : Finset G, A.card = m ∧ (A + A).card = r} ≤
      sInf {r | ∃ A : Finset G, A.card = m ∧ (A.offDiag.image fun p => p.1 + p.2).card = r} + 2 := by
  have ne : {r | ∃ A : Finset G, A.card = m ∧ (A.offDiag.image fun p => p.1 + p.2).card = r}.Nonempty := by
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset G)) (n := m)
      (by rw [card_univ]; exact h2)
    exact ⟨_, A, hA, rfl⟩
  obtain ⟨A₀, hA₀, e₀⟩ := Nat.sInf_mem ne
  rw [← e₀, ← rs_eq_offDiag]
  have hu := hP A₀ (card_pos.mp (by omega))
  rw [hA₀] at hu
  obtain ⟨A₁, hA₁, hu₁⟩ := upper G h1 (by rw [Nat.card_eq_fintype_card]; exact h2)
  have : #(A₁ + A₁) ≤ u (Nat.card G) m := by convert hu₁
  have := Nat.sInf_le (s := {r | ∃ A : Finset G, A.card = m ∧ (A + A).card = r}) ⟨A₁, hA₁, rfl⟩
  omega

/-- Plagne's conjecture for every finite abelian group whose subgroups of odd order are
cyclic (equivalently, whose odd part is cyclic). -/
theorem plagne_oddCyclic_sInf (G : Type w) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : ∀ S : AddSubgroup G, Odd (Nat.card S) → IsAddCyclic S)
    (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ Fintype.card G) :
    sInf {r | ∃ A : Finset G, A.card = m ∧ (A + A).card = r} ≤
      sInf {r | ∃ A : Finset G, A.card = m ∧ (A.offDiag.image fun p => p.1 + p.2).card = r} + 2 :=
  rho_le_of_P G (P_of_oddCyclic G hodd) m h1 h2

/-- Plagne's conjecture for all finite abelian groups, given the bound `P` in odd order. -/
theorem plagne_of_odd
    (hodd : ∀ (H : Type w) [AddCommGroup H] [Finite H], Odd (Nat.card H) → P H)
    (G : Type w) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ Fintype.card G) :
    sInf {r | ∃ A : Finset G, A.card = m ∧ (A + A).card = r} ≤
      sInf {r | ∃ A : Finset G, A.card = m ∧ (A.offDiag.image fun p => p.1 + p.2).card = r} + 2 :=
  rho_le_of_P G (P_of_odd hodd G) m h1 h2

end Plagne
