module
public import SignBounds.Parity
public import SignBounds.Shift
public import SignBounds.TailConditions
import Mathlib.Tactic.Linarith

public section
namespace QuadraticSigns
variable {n : ℕ}

theorem parity_closed (B : Mat n) (ι : Fin 4 ↪ Fin n) (q : Bool) :
    3/64 ≤ prob (fun x => Parity.parity ι x = sign q ∧ 0 ≤ centered B x) :=
  Parity.parity_bound (Certificate.linear_box n) (shifted n) B ι q

theorem parities_of_tie_free (B : Mat n) (ht : ∀ x, centered B x ≠ 0) :
    Tail.Parities (wins B) := by
  intro ι q
  refine (parity_closed B ι q).trans_eq ?_
  simp only [Tail.avg, prob, Parity.parity]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have he : x ∈ wins B ↔ 0 ≤ centered B x := by
    rw [win_mem]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (ht x).symm⟩
  by_cases hp : sign (x (ι 0)) * sign (x (ι 1)) * sign (x (ι 2)) * sign (x (ι 3)) = sign q <;>
    simp [hp,he]

end QuadraticSigns
