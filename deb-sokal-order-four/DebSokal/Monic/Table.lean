module

public import DebSokal.Monic.Recurrence

/-!
# The three coefficient sequences

In the recurrence of Mao, equation (16), allow the derivative multiplier `b` to vary
alongside the intercept `a` and the coefficient `p`. This unnormalized table is the object
of the order-three classification.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen
open Triangles

def table (a p b : ℕ → ℝ) : Array2
  | 0,0 => 1
  | 0,_+1 => 0
  | n+1,0 => a n * table a p b n 0
  | n+1,j+1 => (a n+b n*(j+1:ℝ))*table a p b n (j+1) +
      (p n+b n*((n:ℝ)-j))*table a p b n j

end DebSokal.Three.Gen
