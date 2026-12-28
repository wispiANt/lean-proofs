module

public import SingleTest
public import Saving

@[expose] public section

open Set
namespace TwoColours
variable {r : ℕ} {C : Clock r} {R : ℝ → ℝ} {z : Prices} {dh dy m : ℝ → ℝ}

/-- The joint estimate and single-index reduction both apply at rank four.
Keep the strict weighted conclusion when applying the rank-four clock. -/

theorem weighted_of_two_testsLow (hr : 4 ≤ r) (shape : Shape C R z) (s : SmoothClock C dh dy m)
    (budget : ∀ p ∈ Ioo (0:ℝ) 1, (4*p*(1-p))^r ≤ C.τ p)
    (price : ∀ p ∈ Ioo (0:ℝ) 1, p < C.h p →
      Ceiling (r-1) (p/(1-p)) (1-C.τ p) (R p/C.τ p))
    {δ X Y B : ℝ} {α L : ℕ → ℝ}
    (many : ManyTest C R z dh m δ X Y) (single : SingleTest C R z dh m B α L) :
    Weighted r :=
  weighted_of_joint (by omega) <| joint_of_bill <| bill_of_residual <| residual_of_scalar <|
    (many.joint (single.one (by omega) shape s) shape s (by omega)).scalar shape s budget price

end TwoColours
