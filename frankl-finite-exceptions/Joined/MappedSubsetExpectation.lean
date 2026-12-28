module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
public import Joined.Last.Levels

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- A uniform fixed-size subset can be averaged before or after
applying an injective relabelling of the population. -/
theorem mapped_subset_expectation {α β : Type*} (e : α ↪ β) (S : Finset α)
    (k : ℕ) (F : Finset β → ℝ) :
    Last.Lev.realExpect ((S.map e).powersetCard k) F =
      Last.Lev.realExpect (S.powersetCard k) (fun X => F (X.map e)) := by
  change (𝔼 Y ∈ (S.map e).powersetCard k, F Y) =
    𝔼 X ∈ S.powersetCard k, F (X.map e)
  rw [powersetCard_map e k S,expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]
  rfl

/-- A uniform unused label in an embedded population corresponds to a
uniform label outside the embedded observed set. -/
theorem mapped_unused_expectation {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (S U : Finset α) (F : β → ℝ) :
    Last.Lev.realExpect (S.map e \ U.map e) F =
      Last.Lev.realExpect (S \ U) (fun x => F (e x)) := by
  change (𝔼 y ∈ S.map e \ U.map e, F y) = 𝔼 x ∈ S \ U, F (e x)
  rw [← Finset.map_sdiff,expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]

theorem mapped_subset_expectation_finset {α β : Type*} (e : α ↪ β) (S : Finset α)
    (k : ℕ) (F : Finset β → ℝ) :
    (𝔼 Y ∈ (S.map e).powersetCard k, F Y) =
      𝔼 X ∈ S.powersetCard k, F (X.map e) :=
  mapped_subset_expectation e S k F

theorem mapped_unused_expectation_finset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (S U : Finset α) (F : β → ℝ) :
    (𝔼 y ∈ S.map e \ U.map e, F y) = 𝔼 x ∈ S \ U, F (e x) :=
  mapped_unused_expectation e S U F

end WindowRanks
