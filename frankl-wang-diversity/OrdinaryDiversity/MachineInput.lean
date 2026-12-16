module

public import OrdinaryDiversity.MachineSteps
public import OrdinaryDiversity.Spectrum

@[expose] public section

open Finset
namespace FranklWang.Slice
open Replay

/-- Rank-vector spectral input, stated in raw sums. -/
def LayerEstimate (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) : Prop :=
  let m := Fintype.card α
  ∀ (f : Vec α k) (g : Vec α (k+1)) (b c : ℝ) (h : α → ℝ),
    4 ≤ k → 2*k ≤ m → 0 < b → b ≤ 1/2 → b ≤ c →
    (∀ A, f A = 0 ∨ f A = 1) → (∀ B, g B = 0 ∨ g B = 1) →
    (∀ A B, Disjoint A.val B.val → f A * f B = 0) →
    (∀ A B, A.val ⊆ B.val → f A ≤ g B) →
    (∑ A, f A) = b * m.choose k →
    (∑ B, g B) = c * m.choose (k+1) →
    (∀ i, ∑ A, f A * ({i} : Finset α).containsVec k A =
      (b + (1-prob m k)*h i) * (m-1).choose (k-1)) →
    ∃ (a : α → ℝ) (R T : ℝ), LayerInput univ h a m k b (c-b) R T

end FranklWang.Slice
