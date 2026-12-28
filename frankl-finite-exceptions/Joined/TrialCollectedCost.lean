module

public import Joined.TrialPathCost

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_collected_cost (M H L P η R T n m : ℝ) :
    let B := 8*L*H/η + 4*M*L^2 + 800*H/η^2 + 10*L*H/η
    (n * trialPathCost M H L P η R 1 false = B * (n*R/P^2)) ∧
    (m * trialPathCost M H L P η 1 T false = B * (m*T/P^2)) ∧
    ((n+m) * trialPathCost M H L P η R T true = B * ((n+m)*R*T/(P^2*P))) := by
  intro B
  simp only [B,trialPathCost,Bool.false_eq_true,↓reduceIte,div_eq_mul_inv,mul_inv]
  exact ⟨by ring,by ring,by ring⟩

end Window.Pairs
