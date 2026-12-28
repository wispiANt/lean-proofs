module

public import Joined.SignedHistoryRectangle

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- A finite signed rectangular field represented by terminal
conditional means has the uniform maximal square bound, without a
separate bound on the range of the terminal function. -/
theorem uniform_signed_rectangle_conditional {Ω Ξ H J : Type*}
    [Fintype Ω] [Fintype Ξ] [Fintype H] [Fintype J]
    (N M : ℕ) (h : ℕ → Ω → H) (g : ℕ → Ξ → J) (F : Ω → Ξ → ℝ)
    (A : ℕ → ℕ → Ω → Ξ → ℝ)
    (hA : ∀ i ≤ N, ∀ j ≤ M, ∀ x y,
      A i j x y = finiteHistoryAverage (fun _ => 1)
        (fun z => finiteHistoryAverage (fun _ => 1) (F z) (g j) y) (h i) x)
    (hh : ∀ i j, i ≤ j → ∀ x x', h j x = h j x' → h i x = h i x')
    (hg : ∀ i j, i ≤ j → ∀ y y', g j y = g j y' → g i y = g i y') :
    (𝔼 x : Ω, 𝔼 y : Ξ, (((range (N+1)).sup' nonempty_range_add_one fun i =>
       (range (M+1)).sup' nonempty_range_add_one fun j => |A i j x y|))^2) ≤
      16*(𝔼 x : Ω, 𝔼 y : Ξ, (F x y)^2) := by
  classical
  let C (i j : ℕ) (x : Ω) (y : Ξ) :=
    finiteHistoryAverage (fun _ => 1)
      (fun z => finiteHistoryAverage (fun _ => 1) (F z) (g j) y) (h i) x
  let B := ∑ z : Ω × Ξ, |F z.1 z.2|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hF (x : Ω) (y : Ξ) : |F x y| ≤ B :=
    single_le_sum (fun z _ => abs_nonneg (F z.1 z.2)) (mem_univ (x,y))
  have hSup (x : Ω) (y : Ξ) :
      ((range (N+1)).sup' nonempty_range_add_one fun i =>
        (range (M+1)).sup' nonempty_range_add_one fun j => |A i j x y|) =
      (range (N+1)).sup' nonempty_range_add_one fun i =>
        (range (M+1)).sup' nonempty_range_add_one fun j => |C i j x y| := by
    apply sup'_congr nonempty_range_add_one rfl
    intro i hi
    apply sup'_congr nonempty_range_add_one rfl
    intro j hj
    exact congrArg abs (hA i (Nat.le_of_lt_succ (mem_range.mp hi))
      j (Nat.le_of_lt_succ (mem_range.mp hj)) x y)
  have H := finite_signed_history_rectangle_sup N M (fun _ => 1) (fun _ => 1)
    h g F B hB (fun _ => zero_le_one) (fun _ => zero_le_one) hF hh hg
  dsimp only at H
  simp only [one_mul] at H
  simp only [hSup,expect_eq_sum_div_card,← sum_div,div_div]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right H (by positivity)

end WindowRanks
