module

public import FixedProof.Corner.Defs

@[expose] public section

/-! The two definitions shared by the sharp row facts (verbatim from the interface `IfRow`): the chord `H_l(z)` and `𝒬`. -/
open Finset
namespace Corner
variable {r : ℕ}

namespace Dat
variable (P : Dat r)

/-- the chord `H_l(z)`: `F_{s+1}(z + H_l z) = F_s(z) - b(z) (F_s(z) - F_s(z - l))`, `b(z) = (D - z)/N`. `Hc s D 0 = H s D`. -/
noncomputable def Hc (s : ℕ) (D l z : ℝ) : ℝ :=
  P.rad (s + 1) D (P.F s D z - (D - z) / ((P.n - s : ℕ) : ℝ) * (P.F s D z - P.F s D (z - l))) - z

/-- the paper's `𝒬` of the section `u` with radius `z` (not normalised): first moment of `u` against the lattice ball at `z` -/
noncomputable def Qrow (s : ℕ) (D : ℝ) (u : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ j ∈ range (s + 1), P.W s D j * u j * j - ∑ l ∈ range (P.t + 1), P.W s D (z - l) * (z - l)

end Dat
end Corner
