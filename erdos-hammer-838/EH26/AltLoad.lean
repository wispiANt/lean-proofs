module

public import EH25.GeoFork

/-!
A rational substitute for the harmonic-sum estimate. If each numerator
counts distinct atoms and the denominator counts a nested prefix containing
them, the load in every dyadic interval of denominators is bounded by two.
-/

@[expose] public section
namespace EH26.Alt
open Erdos838.Core
open EH25.Geo
variable {α β : Type}

open Classical in
noncomputable def bit (p : Prop) : Rat := if p then 1 else 0

noncomputable def mass (ys : List β) (A : β → Prop) := total ys (fun y => bit (A y))

theorem unique_mass (xs : List α) (A : α → Prop) (B : Prop)
    (nd : xs.Nodup) (unique : ∀ x z, A x → A z → x = z)
    (inside : ∀ x ∈ xs, A x → B) : mass xs A ≤ bit B := by
  induction xs with
  | nil =>
    change (0:Rat) ≤ bit B
    unfold bit; split <;> decide
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    change bit (A x) + total xs (fun y => bit (A y)) ≤ _
    by_cases ax : A x
    · have z : total xs (fun y => bit (A y)) = 0 := by
        have e : total xs (fun y => bit (A y)) = total xs (fun _ => 0) := by
          apply total_eq
          intro y hy
          exact if_neg (fun ay => no ((unique y x ay ax) ▸ hy))
        rw [e,total_const,Rat.mul_zero]
      unfold bit at *
      rw [z, if_pos ax, if_pos (inside _ (by simp) ax),Rat.add_zero]
      exact Rat.le_refl
    · rw [show bit (A x) = 0 from if_neg ax, Rat.zero_add]
      exact ih nd (fun y hy => inside _ (by simp [hy]))

end EH26.Alt
