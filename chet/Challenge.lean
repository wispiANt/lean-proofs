module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Chet
noncomputable section
open Finset

/-- The thesis parameter c_j is h (j+1). In particular the summand depends
on the dummy index j, as required by the examples and row normalization. -/
def border (h : ℕ → ℝ) (i : ℕ) : ℝ := 1 - ∑ j ∈ range (i+1), h j

def corner (m : ℕ) (h : ℕ → ℝ) : ℝ := 1 - ∑ i ∈ range m, border h i

abbrev Square (m : ℕ) := Matrix (Fin (m+1)) (Fin (m+1)) ℝ

def fill (m : ℕ) (h b : ℕ → ℝ) : Square m :=
  Matrix.of fun i j =>
    if j.val = 0 then b i.val
    else if i.val = m then b (m-j.val)
    else if j.val ≤ i.val+1 then h (i.val+1-j.val) else 0

def matrix (m : ℕ) (h : ℕ → ℝ) : Square m :=
  fill m h (fun i => if i = m then corner m h else border h i)

def truncation (m k : ℕ) (h : ℕ → ℝ) : Square m :=
  fill m (fun j => if j < k then h j else 0)
    (fun j => if j < k then border h j else 0)

/-- Construction 4.27 with m = n - 1. The trace is taken after raising
the truncated matrix to the kth power. -/
def Construction (m : ℕ) (h : ℕ → ℝ) : Prop :=
  0 < h 0 ∧ (h 0)^m = ((m:ℝ)+1)⁻¹ ∧
  ∀ k : ℕ, 0 < k → k < m →
    h k = (1 - Matrix.trace (truncation m k h ^ k)) /
      ((k:ℝ) * ((m:ℝ)-k) * h 0 ^ (k-1))

/-- Mehta's Conjecture 4.37, strong form, for all sizes for which the
positive root in Construction 4.27 is defined. -/
theorem conjecture437 (n : ℕ) (hn : 2 ≤ n) (h : ℕ → ℝ)
    (hc : Construction (n-1) h) (i j : Fin (n-1+1)) :
    0 ≤ matrix (n-1) h i j := by
  sorry

end
theorem exists_construction (n : ℕ) (hn : 2 ≤ n) : ∃ h : ℕ → ℝ, Construction (n-1) h := by
  sorry

end Chet
