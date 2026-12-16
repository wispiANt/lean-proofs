module

public import Challenge.Count

@[expose] public section

/-! The common matrix type, total and cubic expansion. -/

namespace Zhang
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
/-- Square matrices indexed by `n` with entries in `K`. -/
abbrev Mat (n K : Type*) := Matrix n n K
end Zhang

open Zhang Finset
noncomputable section
namespace Recht
variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]

/-- The sum `S A = Σ_i A_i`. -/
def S (A : Fin n → Mat d K) := ∑ i, A i
end Recht

namespace Recht
variable {n : ℕ} {m K : Type*} [Fintype m] [DecidableEq m] [RCLike K]
variable (A : Fin n → Mat m K)

abbrev rest (j : Fin n) := univ.erase j

def T := ∑ i, A i * A i

def U := ∑ i, A i * A i * A i

def V := ∑ i, A i * S A * A i

def F₃ := S A * S A * S A - S A * T A - T A * S A - V A + (2:ℝ) • U A

end Recht
end
