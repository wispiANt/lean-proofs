module

public import EK.Classification
public import EK.Through63
public import EK.FinishLarge
public import EK.Uniform

@[expose] public section


/-! Chi–Wang Conjecture 1.4 for four disjoint members on 4k+1 points. -/

namespace EK
open Finset

/-- The maximum and all its labelled equality cases, for every positive rank. -/
theorem erdos_kleitman (k : ℕ) (hk : 1 ≤ k) : Sharp k := by
  rcases le_or_gt k 63 with h|h
  · exact sharp_through_63 hk h
  exact sharp_large_of_boxes k h (residual_nonneg (by omega)) (Large.uniform_corners k h)

/-- The sharp number is unchanged by allowing the empty set as one
of the four distinct members. -/
theorem maximum (k : ℕ) (hk : 1 ≤ k) :
    IsGreatest {m : ℕ | ∃ F : Family k, NoFour F ∧ F.card = m} (target k) ∧
    IsGreatest {m : ℕ | ∃ F : Family k, ∅ ∉ F ∧ NoFour F ∧ F.card = m} (target k) :=
  (erdos_kleitman k hk).greatest

/-- For k ≥ 2 every extremizer has exactly the two-mark description. -/
theorem equality {k : ℕ} (hk : 2 ≤ k) (F : Family k) :
    NoFour F ∧ F.card = target k ↔
      ∃ M : Finset (Point k), M.card = 2 ∧ F = marked k M :=
  ((erdos_kleitman k (by omega)).2.2 F).trans (extremal_iff hk)

/-- On five points a second orbit has three singletons and omits their
complementary pair. -/
theorem equality_one (F : Family 1) :
    NoFour F ∧ F.card = 28 ↔
      (∃ M : Finset (Point 1), M.card = 2 ∧ F = marked 1 M) ∨
      (∃ T : Finset (Point 1), T.card = 3 ∧ F = exceptional T) := by
  rw [← target_one]
  exact (sharp_one.2.2 F).trans extremal_one_iff

end EK
