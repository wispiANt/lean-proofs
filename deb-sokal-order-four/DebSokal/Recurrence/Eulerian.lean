module

public import DebSokal.Foundation.Minors

/-!
# Eulerian rows and the literal reversal

Define the Eulerian recurrence and reverse the first `n` entries of row `n`. The literal
reversal has a zero initial row. The source convention is restored separately.
-/

@[expose] public section

noncomputable section
namespace Triangles.Deb

def E (r : ℝ) : Array2
  | 0, k => if k = 0 then 1 else 0
  | n+1, 0 => E r n 0
  | n+1, k+1 => (r*n - k) * E r n k + (k + (2 : ℝ)) * E r n (k+1)

def rev (A : Array2) : Array2 := fun n k => if k < n then A n (n-1-k) else 0

end Triangles.Deb
