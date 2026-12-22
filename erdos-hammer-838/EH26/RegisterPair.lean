module

public import EH26.RegisterProcess

/-! Two paths sampled by mass in the same tree share the draws down
to the first split. After that their subtrees are independent. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction EH25.Geo
variable {X : Type}

namespace Process

/-- Uniform control of the conditional risk at each first split is
sufficient. There is no depth factor, since the four alternatives are
weighted by their actual probabilities. -/
def AtSplits (Q : Law X → Law X → Prop) : Process X → Prop
  | .finish _ => True
  | .draw _ A B => AtSplits Q A ∧ AtSplits Q B
  | .split _ A B => Q A.path B.path ∧ AtSplits Q A ∧ AtSplits Q B

theorem AtSplits.imp {P : Process X} {Q R : Law X → Law X → Prop}
    (h : P.AtSplits Q) (r : ∀ L M, Q L M → R L M) : P.AtSplits R := by
  induction P with
  | finish => trivial
  | draw c A B i j => exact ⟨i h.1,j h.2⟩
  | split c A B i j => exact ⟨r _ _ h.1,i h.2.1,j h.2.2⟩

end Process

theorem at_atom {L : Law X} {x : X} {p : Rat} (hx : (x,p) ∈ L.atoms)
    (f : X → Rat) (nf : ∀ u, 0 ≤ f u) : p*f x ≤ L.mean f := by
  rw [Law.mean,sum_total]
  suffices ∀ l : List (X × Rat), l ⊆ L.atoms → (x,p) ∈ l →
      p*f x ≤ total l (fun a => a.2 * f a.1) from this _ (List.Subset.refl _) hx
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro sub mem
    have v (y : X × Rat) (hy : y ∈ a::l) :=
      Rat.mul_nonneg (Rat.le_of_lt (L.positive y (sub hy))) (nf y.1)
    rw [total]
    rcases List.mem_cons.mp mem with rfl|m
    · have := total_nonneg l (fun y => y.2*f y.1) (fun y hy => v y (List.mem_cons_of_mem _ hy))
      dsimp only
      grind
    · have := v a (by simp)
      have := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) m
      grind

end EH26.Registers
