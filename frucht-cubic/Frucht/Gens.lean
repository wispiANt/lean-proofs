module

public import Mathlib

@[expose] public section

namespace Frucht

universe u

noncomputable section

/-- The number of colors, one for each nonidentity group element. -/
def genCount (G : Type u) [Finite G] : ℕ := Nat.card G - 1

theorem genCount_two_le (G : Type u) [Finite G] (h : 3 ≤ Nat.card G) :
    2 ≤ genCount G := by
  unfold genCount
  omega

/-- The Cayley colors enumerate all nonidentity elements, without repetition. -/
def genEquiv (G : Type u) [Group G] [Finite G] :
    Fin (genCount G) ≃ {g : G // g ≠ 1} := by
  classical
  letI := Fintype.ofFinite G
  let s : Finset G := Finset.univ.erase 1
  let e : {g : G // g ≠ 1} ≃ ↥s :=
    Equiv.subtypeEquivRight fun g => by simp [s]
  have h : Fintype.card {g : G // g ≠ 1} = genCount G := by
    rw [Fintype.card_congr e, Fintype.card_coe]
    simp [s, genCount, Nat.card_eq_fintype_card]
  exact (Fintype.equivFinOfCardEq h).symm

#print axioms genCount_two_le
#print axioms genEquiv

end

end Frucht
