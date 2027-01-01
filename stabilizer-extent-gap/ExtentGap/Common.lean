module
public import ExtentGap.Code
noncomputable section
@[expose] public section
open Classical Finset Module
namespace ExtentGap
variable {ι : Type} {j : ℕ}
def Paired (p : ℕ) (X : ι → Bits j) := ∃ e : (Fin p ⊕ Fin p) ↪ ι, ∀ i, X (e (.inl i)) = X (e (.inr i))
def letter (b : Bool) : F := if b then 1 else 0
def coords (X : ι → Bits j) : BCode ι := Submodule.span F (insert (1 : ι → F) (Set.range fun c : Fin j => fun i => letter (X i c)))
def squares (X : ι → Bits j) := coords X * coords X
def qr [Fintype ι] (X : ι → Bits j) := dim (squares X)
def Crowded (p d : ℕ) (X : ι → Bits j) := ∃ H : BCode (Fin j), dim H ≤ d ∧ ∃ e : (Fin p ⊕ Fin p) ↪ ι, ∀ i, vec (X (e (.inl i))) + vec (X (e (.inr i))) ∈ H
def SparseRows [Fintype ι] (m : ℕ) (X : ι → Bits j) := ∃ R : Finset ι, m ≤ 4 * R.card ∧ 100 * dim ((squares X).map (project R)) ≤ m
end ExtentGap
