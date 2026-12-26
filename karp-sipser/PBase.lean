module
public import KarpSipserOrdinary
@[expose] public section
namespace Par
open KS Finset
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
def part (E : V → V → Prop) (i : V) : Finset V :=
 (live (core E)).filter fun j => ∀ S : Finset V, i ∈ S →
   (∀ u v, core E u v → u ∈ S → v ∈ S) → j ∈ S
def big (E : V → V → Prop) := univ.sup fun i => (part E i).card
def isoV (E : V → V → Prop) := univ.filter fun i => ∀ j, ¬ E i j
end
end Par
