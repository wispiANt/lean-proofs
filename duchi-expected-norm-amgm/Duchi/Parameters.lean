module

public import Duchi.Base

@[expose] public section

/-! Keep the definitions using the numeral 2 together, starting with Space,
so Lean shares the same auxiliary numeral proof as in Challenge. -/
noncomputable section
namespace Duchi
open Equiv

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space (ι : Type) := PiLp 2 (fun _ : Perm ι => Plane)

def α (n : ℝ) := 1/(n-2)
def γ (n : ℝ) := 1/((n-1)*(n-2))
def scale (n : ℝ) := n*(n-1)*(n-2)

def arc (s : ℝ) := 0 < s ∧ s^2 ≤ 1/2

/-- (n)₃ (n + 2 + M) / n⁴, where M is the minimum of F. -/
def coefficient (n : ℕ) (M : ℝ) := scale n * ((n:ℝ)+2+M) / (n:ℝ)^4

end Duchi
