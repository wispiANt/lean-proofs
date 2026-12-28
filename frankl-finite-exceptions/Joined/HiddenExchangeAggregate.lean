module

public import Joined.FieldDeletionSwaps
public import Joined.HiddenFieldExchangeTower

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Sum of the actual ordered-transposition increments of a field. -/
noncomputable def hiddenExchangeSum {n : ℕ} (g : Row n → ℝ) (X : Row n) : ℝ :=
  ∑ p : DistinctLabelPair n, (g (X.map (Equiv.swap p.val.1 p.val.2).toEmbedding)-g X)

/-- Sum of the squared actual ordered-transposition increments. -/
noncomputable def hiddenExchangeSquares {n : ℕ} (g : Row n → ℝ) (X : Row n) : ℝ :=
  ∑ p : DistinctLabelPair n, (g (X.map (Equiv.swap p.val.1 p.val.2).toEmbedding)-g X)^2

/-- The exchange sum commutes with the terminal conditional mean.
The squared exchange sum is bounded by the corresponding terminal
conditional mean. -/
theorem hidden_exchange_aggregate_tower {n k l d : ℕ} (mode : HiddenFieldMode)
    (hkl : k ≤ l) (hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ d) (l+d ≤ n) mode) (X : Row n) (hX : X.card = k)
    (h : (hiddenPartRows .contains l X).Nonempty) (g : Row n → ℝ) :
    let F (Y : Row n) := 𝔼 A ∈ hiddenPartRows mode d Y, g A
    hiddenExchangeSum F X = (𝔼 A ∈ hiddenPartRows .contains l X, hiddenExchangeSum F A) ∧
    hiddenExchangeSquares F X ≤ 𝔼 A ∈ hiddenPartRows .contains l X, hiddenExchangeSquares F A := by
  intro F
  constructor
  · simp only [hiddenExchangeSum,expect_sum_comm]
    exact sum_congr rfl (fun p _ => hidden_part_exchange_increment_tower mode hkl hFit X hX
      (Equiv.swap p.val.1 p.val.2) g)
  · simp only [hiddenExchangeSquares,expect_sum_comm]
    exact sum_le_sum (fun p _ => hidden_part_exchange_gamma_tower mode hkl hFit X hX h
      (Equiv.swap p.val.1 p.val.2) g)

end WindowRanks
