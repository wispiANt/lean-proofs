module

public import OrdinaryDiversity.Sections

@[expose] public section

open Finset
namespace FranklWang

/-- The parameters-three common-point assertion needed for the two exclusive sections. -/
def CommonPoint (n t : ℕ) : Prop :=
  ∀ {F : Family n} {a b : Fin n}, uniform F t → intersecting F →
    4 ≤ t → 2*t < n → a ≠ b →
    bound n t + (n-6).choose (t-4) < #(exclusive F b a) + (n-6).choose (t-2) →
    bound n t + (n-6).choose (t-4) < #(exclusive F a b) + (n-6).choose (t-2) →
    ∃ c, a ≠ c ∧ b ≠ c ∧
      #(avoiding (exclusive F b a) c) < (n-6).choose (t-4) ∧
      #(avoiding (exclusive F a b) c) < (n-6).choose (t-4)

end FranklWang
