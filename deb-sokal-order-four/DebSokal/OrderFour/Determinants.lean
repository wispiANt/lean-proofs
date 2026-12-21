module

public import DebSokal.OrderThree.Minors

/-!
# Four-row determinants and root products

Expand a determinant of four coefficient vectors along its first row. The vector `G l 0`
represents the product of the linear factors. Higher indices select factors to replace by
their values at one, summing over the choices.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (Vec S A o)

abbrev Quad := ℤ → ℤ → ℤ → ℤ → ℝ

def det (f g h t : Vec) : Quad := fun i j k l =>
  f i * Three.det g h t j k l - f j * Three.det g h t i k l +
  f k * Three.det g h t i j l - f l * Three.det g h t i j k

def G : List ℝ → ℕ → Vec
  | [],0 => o
  | [],_+1 => 0
  | a::l,0 => A a (G l 0)
  | a::l,j+1 => A a (G l (j+1)) + (1+a) • G l j

end DebSokal.Four
