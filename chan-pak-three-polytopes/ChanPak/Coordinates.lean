module

public import ChanPak.Interfaces
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section


noncomputable section
open Set
open scoped Classical
namespace ChanPak

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def body {P Q : Marked} {n : ℕ} (e : Fin n ≃ Idx P Q) (p q d : ℝ) : Set (E n) :=
  {f | (fun i => f (e.symm i)) ∈ region P Q p q d}

end ChanPak
