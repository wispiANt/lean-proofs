module

public import Joined.TrialSubslice

@[expose] public section

open Finset LastTools
open scoped BigOperators
namespace Window.Pairs

theorem trial_pair_order_symmetry {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a b c d : ℕ)
    (F : Finset α → Finset α → Finset β → Finset β → ℝ) :
    let E := 𝔼 X ∈ powersetCard a (univ : Finset α), 𝔼 Y ∈ powersetCard b (univ \ X),
      𝔼 S ∈ powersetCard c (univ : Finset β), 𝔼 T ∈ powersetCard d (univ \ S), F X Y S T
    E = (𝔼 Y ∈ powersetCard b (univ : Finset α), 𝔼 X ∈ powersetCard a (univ \ Y),
      𝔼 T ∈ powersetCard d (univ : Finset β), 𝔼 S ∈ powersetCard c (univ \ T), F X Y S T) ∧
    E = (𝔼 S ∈ powersetCard c (univ : Finset β), 𝔼 T ∈ powersetCard d (univ \ S),
      𝔼 X ∈ powersetCard a (univ : Finset α), 𝔼 Y ∈ powersetCard b (univ \ X), F X Y S T) := by
  intro E
  constructor
  · refine (uniform_disjoint_swap univ a b (fun X Y =>
      smean univ c (fun S => smean (univ \ S) d (F X Y S)))).trans ?_
    exact smean_congr fun Y _ _ => smean_congr fun X _ _ =>
      uniform_disjoint_swap univ c d (F X Y)
  · unfold E
    calc
      _ = 𝔼 X ∈ powersetCard a (univ : Finset α), 𝔼 S ∈ powersetCard c (univ : Finset β),
            𝔼 T ∈ powersetCard d (univ \ S), 𝔼 Y ∈ powersetCard b (univ \ X), F X Y S T := by
          refine expect_congr rfl fun X _ => ?_
          rw [expect_comm (powersetCard b _)]
          exact expect_congr rfl fun S _ => expect_comm _ _ _
      _ = _ := by
        rw [expect_comm (powersetCard a _)]
        exact expect_congr rfl fun S _ => expect_comm _ _ _

end Window.Pairs
