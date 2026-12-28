module

public import Joined.FiniteMartingaleHorizon
public import Joined.StoppedIntervalMaximal

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- The genuine conditional variance budget on each dyadic stopped
interval gives a common exceptional probability, uniform in the
number of scales. -/
theorem finite_stopped_dyadic_maximal {Ω H : Type*} [Fintype Ω] [Fintype H]
    (N J : ℕ) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x ≤ 1)
    (τ : Ω → ℕ) (η : ℝ) (hη : 0 < η)
    (h : ℕ → Ω → H) (active : ℕ → ℕ → H → Prop) (d : ℕ → Ω → ℝ)
    (hFit : ∀ j < J, ∀ i < N, ∀ x,
      active j i (h i x) → τ x ≤ i ∧ i < τ x+2^(j+1))
    (hHistory : ∀ i ≤ N, ∀ x y, h i x = h i y → ∀ j < i,
      h j x = h j y ∧ d j x = d j y)
    (hMean : ∀ i < N, ∀ y,
      (∑ x ∈ univ.filter (fun x => h i x = y), w x*d i x) = 0)
    (hSecond : ∀ j < J, ∀ i < N, ∀ y, active j i y →
      (∑ x ∈ univ.filter (fun x => h i x = y), w x*(d i x)^2) ≤
        η*∑ x ∈ univ.filter (fun x => h i x = y), w x) :
    (∑ x, if ∃ j < J, ∃ i ≤ N, (2 : ℝ)^j*η^(1/4 : ℝ) ≤
        |∑ k ∈ range i, if active j k (h k x) then d k x else 0|
      then w x else 0) ≤ 4*Real.sqrt η := by
  classical
  let E (j : ℕ) (x : Ω) := ∃ i ≤ N, (2 : ℝ)^j*η^(1/4 : ℝ) ≤
    |∑ k ∈ range i, if active j k (h k x) then d k x else 0|
  refine (le_of_eq ?_).trans (finite_martingale_dyadic_horizon w E η hη J hw (fun j hj => ?_))
  · exact sum_congr rfl fun x _ => by
      by_cases hx : ∃ j < J, E j x <;> simp only [E] at hx <;> simp [E,hx]
  · have ha : 0 < (2 : ℝ)^j*η^(1/4 : ℝ) := by positivity
    have H := finite_stopped_interval_maximal N (2^(j+1)) w hw τ η hη.le
      ((2 : ℝ)^j*η^(1/4 : ℝ)) ha h (active j) d (hFit j hj) hHistory hMean (hSecond j hj)
    have hN : ((2^(j+1) : ℕ) : ℝ) = (2 : ℝ)^(j+1) := by push_cast; rfl
    rw [hN] at H
    refine (le_of_eq ?_).trans (H.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hw₁) (sq_nonneg _)))
    exact sum_congr rfl fun x _ => by
      by_cases hx : E j x <;> simp only [E] at hx <;> simp [E,hx]

end WindowRanks
