module

public import TreeSwitchZero.FormsPaired

@[expose] public section


/-! The coefficient determinant with the reference column placed first. -/
namespace TreeSwitchZero.Residue.Forms
open Matrix MvPolynomial
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]
abbrev Other (r : V) := {j : V // j ≠ r}
abbrev Slot (r : V) := Unit ⊕ Other r
def column (r : V) : Slot r → V := Sum.elim (fun _ => r) Subtype.val
def unitCoeff (p : Pol V) (i : V) : ℝ := eval (fun j => if j = i then 1 else 0) p
def linMatrix (r : V) (p : Slot r → Pol V) : Matrix (Slot r) (Slot r) ℝ :=
  Matrix.of fun i j => unitCoeff (p i) (column r j)
def linDet (r : V) (p : Slot r → Pol V) : ℝ := (linMatrix r p).det

def columnEquiv (r : V) : Slot r ≃ V :=
  Equiv.ofBijective (column r) (by
    constructor
    · rintro (⟨⟩ | ⟨i,hi⟩) (⟨⟩ | ⟨j,hj⟩) <;> simp [column] <;> grind
    · intro i
      by_cases h : i = r
      · exact ⟨.inl (),h.symm⟩
      · exact ⟨.inr ⟨i,h⟩,rfl⟩)
end
end TreeSwitchZero.Residue.Forms
