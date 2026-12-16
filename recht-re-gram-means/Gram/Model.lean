module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
variable {n d : ℕ}

/-- Sum of product Grams by conditioning on the first letter.
For suffix product P the new Gram is (P Aᵢ)ᴴ (P Aᵢ). -/
def gramSum (A : Fin n → Mat d) (replace : Bool) : ℕ → Finset (Fin n) → Mat d
  | 0, _ => 1
  | m+1, s => ∑ i ∈ s, (A i)ᴴ * gramSum A replace m
      (if replace then s else s.erase i) * A i

def iid (A : Fin n → Mat d) (m : ℕ) : Mat d :=
  ((n : ℝ)^m)⁻¹ • gramSum A true m univ

def distinct (A : Fin n → Mat d) (m : ℕ) : Mat d :=
  (n.descFactorial m : ℝ)⁻¹ • gramSum A false m univ

end Gram
