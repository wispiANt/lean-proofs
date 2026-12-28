module

public import Joined.FiniteHistoryRectangle

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

private theorem finite_history_abs_bound {Ω H : Type*} [Fintype Ω]
    (w f : Ω → ℝ) (h : Ω → H) (x : Ω) (hw : ∀ x, 0 ≤ w x) :
    |finiteHistoryAverage w f h x| ≤ finiteHistoryAverage w (fun x => |f x|) h x := by
  classical
  unfold finiteHistoryAverage
  dsimp only
  let S := univ.filter (fun y => h y = h x)
  have hDen : 0 ≤ ∑ y ∈ S, w y := sum_nonneg fun y _ => hw y
  rw [abs_div,abs_of_nonneg hDen]
  apply div_le_div_of_nonneg_right _ hDen
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun y _ => by rw [abs_mul,abs_of_nonneg (hw y)]

/-- The rectangular maximal inequality applies to signed terminal
fields after taking the absolute value of each conditional mean. -/
theorem finite_signed_history_rectangle_sup {Ω Ξ H J : Type*}
    [Fintype Ω] [Fintype Ξ] [Fintype H] [Fintype J]
    (N M : ℕ) (w : Ω → ℝ) (v : Ξ → ℝ)
    (h : ℕ → Ω → H) (g : ℕ → Ξ → J) (F : Ω → Ξ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hF : ∀ x y, |F x y| ≤ B)
    (hh : ∀ i j, i ≤ j → ∀ x x', h j x = h j x' → h i x = h i x')
    (hg : ∀ i j, i ≤ j → ∀ y y', g j y = g j y' → g i y = g i y') :
    let A (i j : ℕ) (x : Ω) (y : Ξ) :=
      finiteHistoryAverage w (fun z => finiteHistoryAverage v (F z) (g j) y) (h i) x
    (∑ x, ∑ y, w x*v y*(((range (N+1)).sup' nonempty_range_add_one fun i =>
       (range (M+1)).sup' nonempty_range_add_one fun j => |A i j x y|))^2) ≤
      16*(∑ x, ∑ y, w x*v y*(F x y)^2) := by
  classical
  intro A
  let G (x : Ω) (y : Ξ) := |F x y|
  let C (i j : ℕ) (x : Ω) (y : Ξ) :=
    finiteHistoryAverage w (fun z => finiteHistoryAverage v (G z) (g j) y) (h i) x
  have hDom (i j : ℕ) (x : Ω) (y : Ξ) : |A i j x y| ≤ C i j x y := by
    refine (finite_history_abs_bound _ _ _ _ hw).trans ?_
    exact finite_history_average_mono _ _ _ _ _ hw (fun z => finite_history_abs_bound _ _ _ _ hv)
  have H := finite_history_rectangle_sup N M w v h g G B hB hw hv
    (fun x y => ⟨abs_nonneg _,hF x y⟩) hh hg
  dsimp only at H
  let S (x : Ω) (y : Ξ) :=
    (range (N+1)).sup' nonempty_range_add_one fun i =>
      (range (M+1)).sup' nonempty_range_add_one fun j => |A i j x y|
  let T (x : Ω) (y : Ξ) :=
    (range (N+1)).sup' nonempty_range_add_one fun i =>
      (range (M+1)).sup' nonempty_range_add_one fun j => C i j x y
  have hS (x : Ω) (y : Ξ) : 0 ≤ S x y :=
    (abs_nonneg (A 0 0 x y)).trans
      ((le_sup' (fun j => |A 0 j x y|) (by simp)).trans
        (le_sup' (fun i => (range (M+1)).sup' nonempty_range_add_one fun j => |A i j x y|) (by simp)))
  have hST (x : Ω) (y : Ξ) : S x y ≤ T x y := by
    apply sup'_le
    intro i hi
    apply sup'_le
    intro j hj
    exact (hDom i j x y).trans ((le_sup' (fun j => C i j x y) hj).trans
      (le_sup' (fun i => (range (M+1)).sup' nonempty_range_add_one fun j => C i j x y) hi))
  have HT : (∑ x, ∑ y, w x*v y*(T x y)^2) ≤ 16*(∑ x, ∑ y, w x*v y*(G x y)^2) := H
  simpa only [S,G,sq_abs] using
    (sum_le_sum (fun x _ => sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hS x y) (hST x y) 2) (mul_nonneg (hw x) (hv y))))).trans HT

end WindowRanks
