module

public import Joined.Recover.MedianPureWidth
public import Joined.Recover.PrefixTiltNoise

@[expose] public section

open Finset

namespace Window.Recover

/-- Data produced by the localization, grid-price, and median steps.
The finite tilted count consumes only these fields. -/
structure TiltSelection (a : Parameters) (D : Family a.n) (J : ℕ)
    (H s ε η : ℝ) where
  family : Family a.n
  subset : family ⊆ D
  loss : ((D \ family).card : ℝ) ≤ η*D.card
  leftWeight : Fin (width a J) → ℝ
  rightWeight : Fin (a.n-width a J) → ℝ
  leftBounds : ∀ x, 0 ≤ leftWeight x ∧ leftWeight x ≤ 1/2
  rightBounds : ∀ x, 0 ≤ rightWeight x ∧ rightWeight x ≤ 1
  rightExceptions : ((univ : Finset (Fin (a.n-width a J))).filter
    (fun x => 1/2 < rightWeight x)).card ≤ a.r
  totalWeight : (∑ x, leftWeight x)+(∑ x, rightWeight x) ≤ 40*H*(a.r : ℝ)/a.ϑ^2
  noise : Row a.n → ℝ
  splitNoise : ∀ (hm : width a J ≤ a.n) A B,
    noise (splitRow hm A B) =
      (∑ x ∈ B, rightWeight x)-(∑ x ∈ A, leftWeight x)+
        ((∑ x, leftWeight x)-(∑ x, rightWeight x))/(a.r : ℝ)
  rankUpper : ∀ X ∈ family, centeredAtWidth a X (width a J) ≤ s/a.ϑ
  scoreUpper : ∀ X ∈ family, centeredAtWidth a X (width a J)+noise X ≤ 2*ε/a.ϑ

end Window.Recover
