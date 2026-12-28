module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

/-- A stage of the repartition schedule pairs rows whose addresses
differ in exactly the tested coordinate. -/
def repartitionPartner {d : ℕ} (j : Fin d) (x : Fin d → Bool) : Fin d → Bool :=
  fun i => if i = j then !x i else x i

/-- Every stage is a perfect pairing: it is an involution with
no fixed row and preserves all other coordinates. -/
theorem repartition_partner_involution {d : ℕ} (j : Fin d) :
    Function.Involutive (repartitionPartner j) ∧
      (∀ x, repartitionPartner j x ≠ x) ∧
      ∀ x i, i ≠ j → repartitionPartner j x i = x i := by
  refine ⟨?_,?_,?_⟩
  · intro x
    funext i
    by_cases h : i = j <;> simp [repartitionPartner,h]
  · intro x h
    have he := congrFun h j
    cases hx : x j <;> simp [repartitionPartner,hx] at he
  · intro x i hi
    simp [repartitionPartner,hi]

/-- Rows contributing to an output after a set of stages have
the same address on every coordinate that has yet to be split. -/
def repartitionAncestor {d : ℕ} (taken : Finset (Fin d)) (x y : Fin d → Bool) : Prop :=
  ∀ i, i ∉ taken → y i = x i

/-- Before a new stage, its two ancestor classes are disjoint.
After the split the class is exactly their union. -/
theorem repartition_ancestor_step {d : ℕ} (taken : Finset (Fin d)) (j : Fin d) (hj : j ∉ taken)
    (x y : Fin d → Bool) :
    (repartitionAncestor (insert j taken) x y ↔
      repartitionAncestor taken x y ∨ repartitionAncestor taken (repartitionPartner j x) y) ∧
    ¬(repartitionAncestor taken x y ∧ repartitionAncestor taken (repartitionPartner j x) y) := by
  constructor
  · constructor
    · intro h
      by_cases he : y j = x j
      · exact Or.inl (fun i hi => by
          by_cases hij : i = j
          · subst i
            exact he
          · exact h i (by simp [hij,hi]))
      · exact Or.inr (fun i hi => by
          by_cases hij : i = j
          · subst i
            cases hx : x j <;> cases hy : y j <;> simp_all [repartitionPartner]
          · simpa only [repartitionPartner,hij,ite_false] using h i (by simp [hij,hi]))
    · intro h i hi
      have hh : i ≠ j ∧ i ∉ taken := by simpa only [mem_insert,not_or] using hi
      rcases h with h | h
      · exact h i hh.2
      · simpa only [repartitionPartner,hh.1,ite_false] using h i hh.2
  · rintro ⟨hl,hr⟩
    have he := (hl j hj).symm.trans (hr j hj)
    cases hx : x j <;> simp [repartitionPartner,hx] at he

/-- Any initial row contributes to each final output after all
binary pairing stages. There are exactly 2^d rows. -/
theorem repartition_binary_schedule_coverage (d : ℕ) :
    Fintype.card (Fin d → Bool) = 2^d ∧
      ∀ x y : Fin d → Bool, repartitionAncestor univ x y := by
  refine ⟨by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool],?_⟩
  intro x y i hi
  exact (hi (mem_univ _)).elim

/-- A simultaneous stage preserves the total whenever each
individual pair preserves its own cutoff sum. -/
theorem repartition_binary_stage_conservation {d : ℕ} (j : Fin d)
    (X Y : (Fin d → Bool) → ℤ)
    (h : ∀ x, X x+X (repartitionPartner j x) = Y x+Y (repartitionPartner j x)) :
    (∑ x, X x) = ∑ x, Y x := by
  let e := (repartition_partner_involution j).1.toPerm _
  have hX : (∑ x, X (repartitionPartner j x)) = ∑ x, X x :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hY : (∑ x, Y (repartitionPartner j x)) = ∑ x, Y x :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hs : (∑ x, (X x+X (repartitionPartner j x))) = ∑ x, (Y x+Y (repartitionPartner j x)) :=
    sum_congr rfl (fun x _ => h x)
  rw [sum_add_distrib,sum_add_distrib,hX,hY] at hs
  linarith


end WindowTree
