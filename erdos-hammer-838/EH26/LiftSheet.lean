module

public import EH26.LiftWord

/-! Enumerate answers to local tests for a whole indexed formula.
Each answer imposes a signed ordered-ring sentence on an increasing
color word. The discrete part is a first-order word formula. -/

@[expose] public section
namespace EH26.Valued.Indexed.Flat
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open EH26.Trajectory (Tape Increasing)
variable {L I F : Type} {n m : Nat}

def orWord (p q : Word L) : Word L := .neg (.both (.neg p) (.neg q))

def close (w : Word L) : Word L := .neg (.bind 0 (.neg w))

theorem orWord_iff (c : Nat → L) (σ : Nat → Nat) (p q : Word L) :
    (orWord p q).holds n c σ ↔ p.holds n c σ ∨ q.holds n c σ := by
  simp only [orWord,Sweep.Formula.holds]
  grind

end EH26.Valued.Indexed.Flat
