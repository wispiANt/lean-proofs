module

public import Challenge.Moments

@[expose] public section

open Matrix Finset Zhang
open scoped MatrixOrder ComplexOrder
namespace Recht.Two
noncomputable section
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]

variable {X : Mat d K}

def pref (k : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range k, x i

section
variable {dim : Type*} [Fintype dim] (d : dim → ℝ)

def order : Fin (Fintype.card dim) ≃ dim :=
  let e := (Fintype.equivFin dim).symm
  Fin.revPerm.trans ((Tuple.sort (d ∘ e)).trans e)

def seq (f : dim → ℝ) (i : ℕ) : ℝ :=
  if h : i < Fintype.card dim then f (order d ⟨i,h⟩) else 0

def desc := seq d d

end

def fan (f : d → ℝ) (k : ℕ) := pref (min k (Fintype.card d)) (desc f)

def ky (h : X.IsHermitian) (k : ℕ) := fan (fun i => |h.eigenvalues i|) k

def negative (h : X.IsHermitian) (k : ℕ) := fan (fun i => max (-h.eigenvalues i) 0) k

def kyFanNorm (X : Mat d K) (k : ℕ) :=
  ky (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.isHermitian k

/-- Negative part on Hermitian matrices, via the Gram square root. -/
def negPart (X : Mat d K) := (1/2:ℝ) • (CFC.sqrt (Xᴴ * X) - X)

end
end Recht.Two
