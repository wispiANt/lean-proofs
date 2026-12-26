module

public import RadoDisk.Step
public import RadoSquare.Step
public import RadoDisk.Plane

/-!
# Disjoint selections for squares and disks

Both theorems improve the bounds in Dall'Ara and Dumitrescu,
*Rado's covering problem for cubes and balls: a survey*, arXiv:2604.17509v3,
§7.2(3). The square theorem is imported from RadoSquare.Step.
-/
public section
namespace DiskSelection
open MeasureTheory Metric

/-- From any finite indexed family of closed disks in the Euclidean plane,
one can select pairwise disjoint members covering at least 5/39 of the
area of the original union. Radii may differ. A tangent pair intersects. -/
theorem five_thirty_ninths {ι : Type} [Finite ι]
    (c : ι → EuclideanSpace ℝ (Fin 2)) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∃ t : Finset ι,
      (t : Set ι).PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
      (5/39) * volume.real (⋃ i, closedBall (c i) (r i)) ≤
        volume.real (⋃ i ∈ t, closedBall (c i) (r i)) :=
  select_plane normal_step c r hr

end DiskSelection
