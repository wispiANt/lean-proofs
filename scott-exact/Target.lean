module

public import Balance

@[expose] public section

noncomputable section
namespace ExactSplit
open Finset TwoColours

def Good {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (H : Family V) : Prop :=
  ∃ A : Finset V, 2^r * (H.filter (· ⊆ A)).card ≤ H.card ∧
    2^r * (H.filter (· ⊆ Aᶜ)).card ≤ H.card

def Statement : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (H : Family V), M ≤ H.card → (∀ e ∈ H, e.card = r) → Good r H

/-- All-colours Theorem 2, a=b=1/2, identical laws. Sample the two
traces independently by choosing edges with replacement. This form only
requests the empirical law. Multiplication by m avoids division by zero. -/
def EqualSaving (r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V) (D : Finset V),
    (∀ e ∈ H, e.card = r) → (∀ e ∈ H, ¬ e ⊆ D) →
    let pairs := ((H ×ˢ H).filter fun ef => ((ef.1 ∩ D) ∩ (ef.2 ∩ D)).Nonempty).card
    ∃ (x : V → ℝ) (p : ℝ), valid x ∧ p ∈ Set.Icc (0:ℝ) 1 ∧
      (∀ i ∈ D, x i = 0 ∨ x i = 1) ∧ (∀ i ∉ D, x i = p) ∧
      2^r * load H x * H.card ≤ (H.card : ℝ)^2 - pairs / (2560 : ℝ) ∧
      2^r * load H (blue x) * H.card ≤ (H.card : ℝ)^2 - pairs / (2560 : ℝ)

end ExactSplit
