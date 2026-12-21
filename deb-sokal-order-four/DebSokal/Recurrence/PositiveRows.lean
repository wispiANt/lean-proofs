module

public import DebSokal.Foundation.Minors

/-!
# Positive-index rows in shifted coordinates

The auxiliary recurrence `a` starts with the unit row. Its index `n` represents Eulerian
row `n + 1`, with the order parameter written as `s + 1`.
-/

@[expose] public section

noncomputable section
namespace DebSokal
def a (s : ℝ) : ℕ → ℕ → ℝ
| 0, j => if j = 0 then 1 else 0
| _+1, 0 => 1
| n+1, j+1 => (j+2 : ℝ)*a s n (j+1) + (((s+1)*(n+1))-j)*a s n j

end DebSokal
