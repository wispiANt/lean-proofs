module

public import Joined.Location.Homogeneous
public import Joined.Window.Basic

@[expose] public section

namespace Window.Location

open Finset
open scoped BigOperators

/-- Transfer a witness through the row maps and then to a cell boundary,
as in §19.4(b). The parameter `gap` bounds the loss from rounding the prefix
down to a cell boundary. -/
theorem end_test_witness {n L r t h gap v boundary : ℕ}
    {X : Fin r → Row L} {Y : Fin r → Row n}
    (hBoundary : boundary ≤ L)
    (hMap : ∀ i, prefixCount boundary (X i) ≤ prefixCount v (Y i))
    (hGap : v ≤ boundary + h + gap)
    (hSlack : h + gap ≤ t)
    (hWitness : t + (∑ i, prefixCount v (Y i)) ≤ v) :
    t - h - gap ≤ (univ \ univ.biUnion X).card := by
  have hSum : (∑ i, prefixCount boundary (X i)) ≤ ∑ i, prefixCount v (Y i) :=
    sum_le_sum fun i _ => hMap i
  let a : Parameters := ⟨r, t - h - gap, L, 0⟩
  have hCount : a.t + (∑ i, prefixCount boundary (X i)) ≤ boundary := by
    dsimp [a]
    omega
  have h := uncovered_of_prefix_sum a hBoundary X hCount
  have hEq : (univ.filter fun x => ∀ i, x ∉ X i) = (univ \ univ.biUnion X) := by
    ext x
    simp
  rw [hEq] at h
  exact h

end Window.Location
