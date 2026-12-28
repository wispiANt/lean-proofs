module

public import Mathlib.Tactic
public import Joined.SmoothParts

@[expose] public section

open Finset Window
open scoped BigOperators

namespace Window.Pairs
noncomputable section

private theorem complement_in_slice {n k : ℕ}
    {A : Window.Row n} (hA : A ∈ Window.slice n k) :
    Aᶜ ∈ Window.slice n (n-k) := by
  have hc := (mem_powersetCard.mp hA).2
  exact mem_powersetCard.mpr ⟨subset_univ _, by simp [card_compl,hc]⟩

private theorem score_neg_complement {n : ℕ} {b : Fin n → ℝ} (hb : Centered b)
    (A : Window.Row n) : score (-b) Aᶜ = score b A := by
  have h := sum_add_sum_compl A b
  change (∑ i, b i) = 0 at hb
  simp only [score, Pi.neg_apply, sum_neg_distrib]
  linarith only [h,hb]

private theorem smooth_expectation_complement {n k : ℕ} (hk : k ≤ n)
    {b : Fin n → ℝ} (hb : Centered b) (f : ℝ → ℝ) :
    expectation (slice n k) (fun X => f (score b X)) =
      expectation (slice n (n-k)) (fun X => f (score (-b) X)) := by
  have hcard : (slice n k).card = (slice n (n-k)).card := by
    simp only [slice, card_powersetCard, card_univ, Fintype.card_fin]
    exact (Nat.choose_symm hk).symm
  unfold expectation
  rw [hcard]
  congr 1
  refine sum_bij (fun X _ => Xᶜ) (fun _ h => complement_in_slice h) ?_ ?_ ?_
  · intro A _ B _ h
    exact compl_injective h
  · intro B hB
    have hc := complement_in_slice hB
    rw [Nat.sub_sub_self hk] at hc
    exact ⟨Bᶜ, hc, compl_compl B⟩
  · intro A _
    rw [score_neg_complement hb A]

/-- The smooth normal comparison of §2.12 for all sample sizes.
For a sample above half the part size, sample the complement with
negated coefficients and keep the same score and variance. -/
theorem smooth_normal_all_slice_sizes :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ), k ≤ n →
      ∀ (b : Fin n → ℝ), Centered b → ∀ f : ℝ → ℝ, SmoothTest f →
        |expectation (slice n k) (fun X => f (score b X)) -
          gaussianMean (Real.sqrt (sliceVariance k (score b))) f| ≤
          C * (((min k (n-k) : ℕ) : ℝ) / n * (∑ i, |b i|^3) +
            sliceVariance k (score b) / n) := by
  obtain ⟨C,hC,hSingle,_,_⟩ := WindowCompare.smooth_normal
  refine ⟨C,hC,?_⟩
  intro n k hk b hb f hf
  by_cases hs : 2*k ≤ n
  · rw [min_eq_left (by omega : k ≤ n-k)]
    exact hSingle n k hs b hb f hf
  · have hb' : Centered (-b) := by
      unfold Centered at hb ⊢
      simpa using congrArg Neg.neg hb
    have hvar : sliceVariance k (score b) = sliceVariance (n-k) (score (-b)) := by
      unfold sliceVariance
      have hh := smooth_expectation_complement hk hb (fun x => x)
      change expectation (slice n k) (score b) = expectation (slice n (n-k)) (score (-b)) at hh
      rw [hh]
      exact smooth_expectation_complement hk hb (fun x =>
        (x - expectation (slice n (n-k)) (score (-b))) ^ 2)
    have hsmall := hSingle n (n-k) (by omega) (-b) hb' f hf
    rw [min_eq_right (by omega : n-k ≤ k), smooth_expectation_complement hk hb f, hvar]
    simpa only [smoothError, Pi.neg_apply, abs_neg] using hsmall

end
end Window.Pairs
