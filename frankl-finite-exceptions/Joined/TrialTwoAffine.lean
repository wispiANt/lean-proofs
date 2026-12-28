module

public import Joined.TrialSliceCoordinates
public import Joined.TrialTwoSmoothSlices

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialAffineVar {α : Type*} (S : Finset α) (k : ℕ) (c : α → ℝ) (a : ℝ) :=
  let n := (S.card : ℝ)
  k * (n-k) / (n*(n-1)) * ∑ x ∈ S, (a * (c x - labelAverage S c))^2

noncomputable def trialAffineLoss {α : Type*} (S : Finset α) (k : ℕ) (c : α → ℝ) (a : ℝ) :=
  (min k (S.card-k) : ℕ) / (S.card : ℝ) * (∑ x ∈ S, |a * (c x - labelAverage S c)|^3) +
    trialAffineVar S k c a / S.card

theorem trial_two_affine :
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (k l : ℕ), k ≤ S.card → l ≤ T.card →
    ∀ (c : α → ℝ) (d : β → ℝ) (a ρ : ℝ)
    (f : ℝ → ℝ), SmoothTest f → LipschitzWith 1 f →
    ∀ ν τ : ℝ, 0 ≤ τ →
      let μ := ρ + a*k*labelAverage S c + a*l*labelAverage T d
      |(𝔼 X ∈ S.powersetCard k, 𝔼 Y ∈ T.powersetCard l,
          f (ρ + a*(∑ x ∈ X, c x) + a*(∑ y ∈ Y, d y))) -
        gaussianMean τ (fun x => f (ν+x))| ≤
        C * (trialAffineLoss S k c a + trialAffineLoss T l d a) +
          |μ-ν| + |trialAffineVar S k c a + trialAffineVar T l d a-τ^2|/2 := by
  obtain ⟨C,hC,h⟩ := trial_two_smooth_slices
  refine ⟨C,hC,?_⟩
  intro α β _ _ S T k l hk hl c d a ρ f hf hlip ν τ hτ μ
  obtain ⟨b,hb,hb₃,hb₂,hX⟩ := trial_slice_coordinates S k hk c a
  obtain ⟨e,he,he₃,he₂,hY⟩ := trial_slice_coordinates T l hl d a
  have H := h _ _ _ _ hk hl b e hb he f hf hlip μ ν τ hτ
  dsimp only at H
  rw [hb₃,hb₂,he₃,he₂] at H
  refine le_trans (le_of_eq ?_) H
  congr 2
  refine (hX (fun x => 𝔼 Y ∈ T.powersetCard l, f (ρ + x + a*(∑ y ∈ Y, d y)))).trans ?_
  refine expect_congr rfl fun X _ => ?_
  refine (hY (fun y => f (ρ + (a*k*labelAverage S c + score b X) + y))).trans ?_
  refine expect_congr rfl fun Y _ => ?_
  unfold μ
  congr 1
  ring

end Window.Pairs
