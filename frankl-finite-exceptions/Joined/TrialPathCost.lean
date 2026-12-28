module

public import Joined.TrialBandRoom

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialPathWeight {α β : Type*} (c : α → ℝ) (d : β → ℝ)
    (P : ℝ) (weight : ℝ → ℝ → ℝ) (b u w : ℝ × ℝ) (mixed : Bool)
    (X Y : Finset α) (U V : Finset β) : ℝ :=
  let Δ (t : ℝ × ℝ) := P * (weight t.1 t.2 - weight t.1 (t.2-1/P))
  let t := trialPartScore c d P X U • u + (trialPartScore c d P Y V • w + b)
  if mixed then Δ t - Δ (t-(0,1/P)) else Δ t

noncomputable def trialPathCost (M H L P η R T : ℝ) (mixed : Bool) :=
  (if mixed then 1/P else 1) * (((↑(8 : ℕ) : ℝ)*L*H/η + (↑(4 : ℕ) : ℝ)*M*L^2 + (↑(800 : ℕ) : ℝ)*H/η^2) / P^2 * (R*T) +
    ((↑(10 : ℕ) : ℝ)*L*H/η) / P^2 * (R*T))

theorem trial_path_cost_mono (M H K L P η R T : ℝ) (mixed : Bool) (h : H ≤ K)
    (hL : 0 ≤ L) (hP : 1 ≤ P) (hη : 0 < η) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    trialPathCost M H L P η R T mixed ≤ trialPathCost M K L P η R T mixed := by
  unfold trialPathCost
  cases mixed <;> simp only [Bool.false_eq_true,↓reduceIte,one_mul] <;> gcongr

end Window.Pairs
