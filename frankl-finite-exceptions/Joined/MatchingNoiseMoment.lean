module

public import Joined.MatchingNoiseOperator

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- Conditional expectation over independent swap decisions, starting
from the fixed observation. The first argument of F is the unperturbed
observation and the second is the observation after all swaps. -/
noncomputable def matchingNoiseSquaredChange {Ω : Type*} (p : ℝ)
    (xs : List (Equiv.Perm Ω)) (f : Ω → ℝ) (x : Ω) : ℝ :=
  matchingNoiseAverage p xs (fun y => (f y-f x)^2) x

private theorem matching_noise_preserves_sum {Ω : Type*} [Fintype Ω]
    (p : ℝ) (xs : List (Equiv.Perm Ω)) (f : Ω → ℝ) :
    (∑ x, matchingNoiseAverage p xs f x) = ∑ x, f x := by
  induction xs with
  | nil => rfl
  | cons σ xs ih =>
    simp only [matchingNoiseAverage,sum_add_distrib,← mul_sum]
    rw [show (∑ x, matchingNoiseAverage p xs f (σ x)) =
      ∑ x, matchingNoiseAverage p xs f x from Equiv.sum_comp σ _]
    rw [ih]
    ring

private theorem matching_noise_rec_linear {Ω : Type*} (p : ℝ)
    (xs : List (Equiv.Perm Ω)) (f g : Ω → ℝ) (b : ℝ) (x : Ω) :
    matchingNoiseAverage p xs (fun y => f y + b*g y) x =
      matchingNoiseAverage p xs f x + b*matchingNoiseAverage p xs g x := by
  induction xs generalizing x with
  | nil => rfl
  | cons σ xs ih =>
    simp only [matchingNoiseAverage, ih]
    ring

private theorem matching_noise_const {Ω : Type*} (p : ℝ)
    (xs : List (Equiv.Perm Ω)) (b : ℝ) (x : Ω) :
    matchingNoiseAverage p xs (fun _ => b) x = b := by
  induction xs generalizing x with
  | nil => rfl
  | cons σ xs ih => simp only [matchingNoiseAverage,ih]; ring

/-- The variance of a perturbation by independent matching swaps is
at most the swap probability times the sum of its individual squared
increments. Every swap is taken on the original coordinate law. -/
theorem matching_noise_squared_change_bound {Ω : Type*} [Fintype Ω]
    (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (xs : List (Equiv.Perm Ω))
    (hInv : ∀ σ ∈ xs, Function.Involutive σ)
    (hPair : xs.Pairwise (fun σ τ => ∀ x, σ (τ x) = τ (σ x))) (f : Ω → ℝ) :
    (∑ x, matchingNoiseSquaredChange p xs f x) ≤
      p*((xs.map fun σ => ∑ x, (f x-f (σ x))^2).sum) := by
  let A := matchingNoiseAverage p xs
  have hE (x : Ω) : matchingNoiseSquaredChange p xs f x =
      A (fun y => (f y)^2) x - 2*f x*A f x + (f x)^2 := by
    unfold matchingNoiseSquaredChange
    have h (y : Ω) : (f y-f x)^2 = ((f y)^2+(-2*f x)*f y)+1*(f x)^2 := by ring
    simp only [h,matching_noise_rec_linear,matching_noise_const,A]
    ring
  have hS : (∑ x, matchingNoiseSquaredChange p xs f x) =
      2*(∑ x, f x*(f x-A f x)) := by
    simp only [hE,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum]
    rw [matching_noise_preserves_sum]
    simp only [mul_sub,sum_sub_distrib,← pow_two]
    ring
  rw [hS]
  have H := matching_noise_inner_loss_bound p hp xs hInv hPair f
  dsimp only [A]
  linarith only [H]

end WindowRanks
