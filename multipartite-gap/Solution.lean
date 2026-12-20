module
public import Multipartite
@[expose] public section
open Filter
namespace Gap.Answer

theorem spanningLower : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
  ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ Real.exp (c*r) →
    ∃ G : Graph k r, G.Spanning ∧ (2-ε)*r ≤ (G.cost : ℝ) :=
  by exact Gap.lower

theorem exponentialUpper : ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧
  ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → Real.exp (c*r) ≤ (k : ℝ) →
    ∀ G : Graph k r, (G.cost : ℝ) ≤ (2-ε)*r :=
  by exact Gap.upper

theorem endpointCover : ∀ k r : ℕ, 2 ≤ k → 2 ≤ r →
  ∀ G : Graph k r, G.cost ≤ 2*r-1 :=
  by exact Gap.universal

theorem sharpTransition : ∀ s (k : ℕ → ℕ), (∀ r, 2 ≤ k r) →
  (NearTwo s k ↔ Tendsto (fun r => Real.log (k r) / r) atTop (nhds 0)) :=
  by exact Gap.transition

theorem bothDiagonals : ∀ s, NearTwo s id ∧ NearTwo s (fun r => r+1) :=
  by exact Gap.diagonals

theorem shiftedNegations : ∀ᶠ r : ℕ in atTop,
  (∃ G : Graph r (r-1), G.Spanning ∧ r-1 < G.cost) ∧
  (∃ G : Graph (r-1) (r-1), G.Spanning ∧ r-1 < G.cost) :=
  by exact Gap.shifted

theorem threeParts : Exact 3 5 :=
  by exact Gap.Four.tripartite

theorem fourColors : Exact 2 6 ∧ ThreeParts ∧ ∀ k, 4 ≤ k → Exact k 4 :=
  by exact Gap.Four.row
end Gap.Answer
