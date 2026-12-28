module

public import Joined.TrialCenteredBaseline
public import Joined.TrialFixedSum

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_fixed_calibration {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (hP : 0 < P) (z : ℤ)
    (F : ℝ → ℝ → ℝ) (v : ℝ≥0) (M decay : ℝ) (hF : AllowedWeight F v M decay)
    (err : TrialOrders α β → ℝ) (E : ℝ) :
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    let O := trialOrdersAt α β s t
    let T := trialFixedContrast A C B D c d P z
    TrialReadFits A B 0 0 s t →
    (∀ p w, |(𝔼 o ∈ O, deriv (F (T p o)) w) - 1| ≤ err p) →
    (𝔼 p, err p ^ 2) ≤ E^2 →
    (𝔼 p, ((𝔼 o ∈ O, trialSplitWeight A C B D c d P F z p o 0)-1)^2) ≤ E^2 := by
  intro s t O T hfit herr hE
  refine le_trans (expect_le_expect fun p _ => ?_) hE
  let u := z/P - trialAggregateScore c d P s t p - 1/P
  have he := trial_central_increment_calibration O (T p) F (fun x => deriv (F x))
    P u (err p) hP (fun x w => (hF.2.1 x).2.differentiableAt.hasDerivAt) (herr p)
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) (le_trans (le_of_eq ?_) he) _
  congr 2
  refine expect_congr rfl fun o ho => ?_
  have hx := trial_fixed_sum A C B D c d P z p o hfit ho
  simp only [trialSplitWeight,T,trialFixedContrast,sub_zero,u,s,t,trialRankWeight,← hx]
  ring_nf

end Window.Pairs
