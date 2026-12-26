module
public import PBase
@[expose] public section
namespace Par
open Finset KS KSRandom KSDouble Pin
noncomputable section
open scoped Classical
variable {n : ℕ}

def add (s : Board n) (x y z : Fin n) := insert (U.key x y) (insert (U.key x z) s)

/-- Reverse switches use the original degree for the centre but degrees
in the surviving graph for its two neighbours. -/
def Tag (s : Board n) (x y z : Fin n) : Prop :=
  x ∈ W s ∧ y ∈ W s ∧ z ∈ W s ∧ y < z ∧
  (∀ i, U.net s x i ↔ i = y ∨ i = z) ∧
  Two (U.net s) ((W s).erase x) y ∧ Two (U.net s) ((W s).erase x) z

def revV (s : Board n) : Finset (Fin n) :=
  univ.filter fun x => ∃ y z, Tag s x y z

end
end Par
