module

public import EH26.SweepPairs

/-! Uniform menus for one pass with a hereditary continuation language.
The continuation can depend on the entire output word. -/

@[expose] public section
namespace EH26.Sweep
open EH25.SweepCodes
variable {X Y : Type}

def Over (R : X → Prop) (xs : List X) := ∀ x ∈ xs, R x

@[simp] theorem over_nil (R : X → Prop) : Over R [] := by simp [Over]
@[simp] theorem over_cons (R : X → Prop) (x : X) (xs : List X) :
    Over R (x::xs) ↔ R x ∧ Over R xs := by simp [Over]
@[simp] theorem over_append (R : X → Prop) (xs ys : List X) :
    Over R (xs ++ ys) ↔ Over R xs ∧ Over R ys := by simp [Over]; grind

end EH26.Sweep
