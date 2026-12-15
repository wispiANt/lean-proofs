module

public import Mathlib
public import SquareDifference.DenseMajority
public import SquareDifference.Parameters
public import SquareDifference.Bounds

@[expose] public section

/-!
# Conjecture 6.4 of Alweiss

`conjecture_6_4_witness`: for `k, g ≥ 3`, `density_majority` discharges the majority premise of
`of_density_majority`, giving one finite `X` whose induced square-difference graph is not
`k`-colorable and has every cycle longer than `g`.

`exists_induced_large_chromatic_girth`: for all `k, g`, apply the witness at `max 3 k`, `max 3 g`,
turn both bounds into `ℕ∞` with `witness_bounds` (same induced graph), and weaken by `k ≤ max 3 k`,
`g ≤ max 3 g`. `Solution.lean` restates the Challenge theorem `Alweiss.conjecture_6_4` and proves it
by applying `exists_induced_large_chromatic_girth`.
-/

namespace Alweiss

open Finset

theorem conjecture_6_4_witness (k g : ℕ) (hk : 3 ≤ k) (hg : 3 ≤ g) :
    ∃ X : Finset ℤ, ¬ (squareGraph.induce (↑X : Set ℤ)).Colorable k ∧
      ∀ (v : (↑X : Set ℤ)) (c : (squareGraph.induce (↑X : Set ℤ)).Walk v v),
        c.IsCycle → g < c.length :=
  of_density_majority k g hk hg (density_majority k hk)

theorem exists_induced_large_chromatic_girth (k g : ℕ) :
    ∃ X : Finset ℤ,
      (k : ℕ∞) < (squareGraph.induce (↑X : Set ℤ)).chromaticNumber ∧
      (g : ℕ∞) < (squareGraph.induce (↑X : Set ℤ)).egirth := by
  obtain ⟨X, hcol, hcyc⟩ :=
    conjecture_6_4_witness (max 3 k) (max 3 g) (le_max_left 3 k) (le_max_left 3 g)
  obtain ⟨h1, h2⟩ := witness_bounds (max 3 k) (max 3 g) (le_max_left 3 k) (le_max_left 3 g) X hcol hcyc
  refine ⟨X, lt_of_le_of_lt ?_ h1, lt_of_le_of_lt ?_ h2⟩
  · exact_mod_cast le_max_right 3 k
  · exact_mod_cast le_max_right 3 g

end Alweiss
