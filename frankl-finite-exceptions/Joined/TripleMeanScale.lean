module

public import Joined.SampledCentering

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def tripleNominal {α : Type*} (M : Finset α) (D k : ℕ)
    (c : α → ℝ) (a P : ℝ) :=
  (k*((D:ℝ)-k)/(D*((D:ℝ)-1))*a^2)*((D:ℝ)/M.card * ∑ x ∈ M, c x^2)/P^2

noncomputable def tripleBiasCost {α : Type*} (M : Finset α) (D k : ℕ)
    (c : α → ℝ) (a b P : ℝ) :=
  ((a*k/D-b)/P)^2 * ((D:ℝ)*(M.card-D)/(M.card*((M.card:ℝ)-1)) * ∑ x ∈ M, c x^2)

theorem triple_mean_scale {α : Type*} [DecidableEq α] (M : Finset α) (c : α → ℝ)
    (hc : ∑ x ∈ M, c x = 0) (D k : ℕ) (hd : D ≤ M.card) (a b P : ℝ) :
    LastTools.smean M D (fun A =>
      (a/P*k*labelAverage A c-b*((∑ x ∈ A, c x)/P))^2) =
        tripleBiasCost M D k c a b P := by
  unfold tripleBiasCost
  rw [← smean_sq hd hc,← smean_mul_left]
  refine smean_congr fun A _ hA => ?_
  unfold labelAverage
  rw [hA]
  ring

end Window.Pairs
