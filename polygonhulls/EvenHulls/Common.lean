module

public import EvenHulls.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace EvenHulls

def det (x y : Point) : ℝ := x.1 * y.2 - x.2 * y.1
def dot (x y : Point) : ℝ := x.1 * y.1 + x.2 * y.2

end EvenHulls
