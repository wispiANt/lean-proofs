module

public import Joined.FinitePredictableFirstHit
public import Joined.StoppedIntervalSquare

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- The conditional variance budget from a random stop also controls
the maximal partial sum of the predictable stopped increments. -/
theorem finite_stopped_interval_maximal {Ω H : Type*} [Fintype Ω] [Fintype H]
    (N n : ℕ) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (τ : Ω → ℕ) (η : ℝ) (hη : 0 ≤ η) (a : ℝ) (ha : 0 < a)
    (h : ℕ → Ω → H) (active : ℕ → H → Prop) (d : ℕ → Ω → ℝ)
    (hFit : ∀ i < N, ∀ x, active i (h i x) → τ x ≤ i ∧ i < τ x+n)
    (hHistory : ∀ i ≤ N, ∀ x y, h i x = h i y → ∀ j < i,
      h j x = h j y ∧ d j x = d j y)
    (hMean : ∀ i < N, ∀ y,
      (∑ x ∈ univ.filter (fun x => h i x = y), w x*d i x) = 0)
    (hSecond : ∀ i < N, ∀ y, active i y →
      (∑ x ∈ univ.filter (fun x => h i x = y), w x*(d i x)^2) ≤
        η*∑ x ∈ univ.filter (fun x => h i x = y), w x) :
    (∑ x, if ∃ i ≤ N, a ≤ |∑ j ∈ range i, if active j (h j x) then d j x else 0|
      then w x else 0) ≤ ((n : ℝ)*η*∑ x, w x)/a^2 := by
  classical
  let M (i : ℕ) (x : Ω) := ∑ j ∈ range i, if active j (h j x) then d j x else 0
  have hAdapt (i : ℕ) (hi : i ≤ N) (x y : Ω) (he : h i x = h i y) :
      M i x = M i y := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨h₁,h₂⟩ := hHistory i hi x y he j (mem_range.mp hj)
    rw [h₁,h₂]
  have hΔ (i : ℕ) (x : Ω) : M (i+1) x-M i x = if active i (h i x) then d i x else 0 := by
    simp only [M,sum_range_succ,add_sub_cancel_left]
  have hD (i : ℕ) (hi : i < N) (y : H) :
      (∑ x ∈ univ.filter (fun x => h i x = y), w x*(M (i+1) x-M i x)) = 0 := by
    simp only [hΔ]
    by_cases hy : active i y
    · exact (sum_congr rfl fun x hx => by
        simp only [(mem_filter.mp hx).2,if_pos hy]).trans (hMean i hi y)
    · exact sum_eq_zero fun x hx => by simp only [(mem_filter.mp hx).2,if_neg hy,mul_zero]
  have hNest {i j : ℕ} (hj : j ≤ N) (hij : i ≤ j) (x y : Ω) (he : h j x = h j y) :
      h i x = h i y := by
    rcases lt_or_eq_of_le hij with hLt|rfl
    · exact (hHistory j hj x y he i hLt).1
    · exact he
  let boundedHistory (i : ℕ) := h (min i N)
  have hHist (i j : ℕ) (hij : i ≤ j) (x y : Ω) (he : boundedHistory j x = boundedHistory j y) :
      boundedHistory i x = boundedHistory i y := by
    exact hNest (min_le_right _ _) (min_le_min_right _ hij) x y he
  have hAdapt' : ∀ i ≤ N, ∀ x y, boundedHistory i x = boundedHistory i y → M i x = M i y := by
    intro i hi x y H
    exact hAdapt i hi x y (by simpa only [boundedHistory,min_eq_left hi] using H)
  have hD' (i : ℕ) (hi : i < N) (y : H) :
      (∑ x ∈ univ.filter (fun x => boundedHistory i x = y), w x*(M (i+1) x-M i x)) = 0 := by
    simpa only [boundedHistory,min_eq_left hi.le] using hD i hi y
  have hSquare := finite_stopped_interval_square N n w hw τ η hη h active d hFit
    (fun i hi => hHistory i hi.le) hMean hSecond
  exact (finite_predictable_first_hit_bound N w M boundedHistory a ha hw hHist hAdapt' hD').trans
    (div_le_div_of_nonneg_right hSquare (sq_nonneg a))

end WindowRanks
