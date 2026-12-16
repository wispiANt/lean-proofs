module

public import OrdinaryDiversity.SliceWeights

@[expose] public section

open Finset Matrix
noncomputable section
namespace FranklWang.Slice
variable {α : Type} [DecidableEq α] [Fintype α] {k t j : ℕ}

def inc (α : Type) [DecidableEq α] (k t : ℕ) : Matrix (Rank α t) (Rank α k) ℝ :=
  Matrix.of fun B A => if A.val ⊆ B.val then 1 else 0

def avg (t : ℕ) (v : Vec α k) : Vec α t :=
  (t.choose k : ℝ)⁻¹ • (inc α k t *ᵥ v)
