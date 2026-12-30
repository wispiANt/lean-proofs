module
public import SignBounds.Aggregate
public import SignBounds.TailReduce

public section
namespace QuadraticSigns
variable {n : ℕ}

theorem closedSignsCore (B : Mat n) (hs : (∀ i j, B i j = B j i)) :
    2/15 < prob (fun x => form B x ≤ B.trace) ∧
    2/15 < prob (fun x => form B x ≥ B.trace) := by
  have _symmetry := hs
  exact closed_of_normalized (fun _ => Budget.normalized Tail.closed_reduce) B

end QuadraticSigns
