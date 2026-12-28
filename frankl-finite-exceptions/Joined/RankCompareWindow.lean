module

public import Joined.RankComparisonBounds
public import Joined.TailComparison

@[expose] public section

open Finset Window

namespace WindowRanks

/-- The two estimates in the original comparison window become a
single weighted estimate with an exponential factor. The outer
inequality uses a bound on the rank ratio. The inner inequality
uses the fourth root of the converted crossing estimate. -/
theorem rank_compare_window_point {a : Parameters} (v : Split a) (D : Family a.n)
    (c : ℝ) (hc : 0 < c) (j l : ℕ)
    (hsmall : v.p D j ≤ Real.exp (-(c * a.r)))
    (hpair : v.p D j ≤ 16 * (a.r : ℝ)^4 * (v.reject D l)^2)
    (hcases : v.W j ≤ Real.exp (c * a.r / 8) * v.W (-(l : ℤ)) ∨
      (v.W j ≤ v.W 0 * Real.exp (v.ell * j) ∧
       v.W 0 ≤ v.W (-(l : ℤ)) * Real.exp (v.ell * j) ∧
       v.W j * v.p D j ≤ Real.exp (c * a.r / 2) * v.W 0 / (Real.exp (v.ell * j))^7)) :
    v.W j * v.p D j ≤ 4 * (a.r : ℝ)^2 * Real.exp (-(c * a.r / 8)) *
      (v.W (-(l : ℤ)) * v.reject D l) := by
  let r : ℝ := a.r
  let w := v.W j
  let W := v.W (-(l : ℤ))
  let U := v.W 0
  let p := v.p D j
  let d := v.reject D l
  have hW : 0 ≤ W := by unfold W Split.W; positivity
  have hw : 0 ≤ w := by unfold w Split.W; positivity
  have hU : 0 ≤ U := by unfold U Split.W; positivity
  have hp : 0 ≤ p := by unfold p Split.p; positivity
  have hd : 0 ≤ d := by unfold d Split.reject; positivity
  have hpair' : p ≤ ((4 * r^2) * d)^2 := by
    calc
      _ ≤ 16 * r^4 * d^2 := hpair
      _ = _ := by ring
  have he2 : (Real.exp (-(c * r / 2)))^2 = Real.exp (-(c * r)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have he4 : (Real.exp (-(c * r / 4)))^4 = Real.exp (-(c * r)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rcases hcases with h | ⟨h₁, h₂, h₃⟩
  · have hb := tail_point_outer hW hp hd (by positivity) (by positivity) (by positivity)
      h hpair' (he2 ▸ hsmall)
    calc
      _ ≤ Real.exp (c * r / 8) * (4 * r^2) * Real.exp (-(c * r / 2)) * (W * d) := hb
      _ = 4 * r^2 * Real.exp (-(3 * c * r / 8)) * (W * d) := by
        rw [mul_comm (Real.exp (c * r / 8)), mul_assoc (4 * r^2), ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by
        have h₀ : 0 ≤ c * r := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [h₀])) (by positivity)) (mul_nonneg hW hd)
  · have hfour : (Real.exp (c * r / 8))^4 = Real.exp (c * r / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hcross : w * p ≤ (Real.exp (c * r / 8))^4 * U / (Real.exp (v.ell * j))^7 := by
      rw [hfour]
      exact h₃
    have hdecay : p ≤ (Real.exp (-(c * r / 4)))^4 := he4 ▸ hsmall
    calc
      _ ≤ Real.exp (c * r / 8) * (4 * r^2) * Real.exp (-(c * r / 4)) * (W * d) :=
        tail_point_inner hw hU hW hp hd (Real.exp_pos _) (by positivity)
          (by positivity) (by positivity) h₁ h₂ hcross hpair' hdecay
      _ = _ := by
        change _ = 4 * r^2 * Real.exp (-(c * r / 8)) * (W * d)
        rw [mul_comm (Real.exp (c * r / 8)), mul_assoc (4 * r^2), ← Real.exp_add]
        congr 2
        ring

/-- The comparison and separate remainder give an explicit finite
upper-tail inequality with a factor (4r^3 e^{-cr/8}). -/
theorem rank_compare_window_tail {a : Parameters} (v : Split a) (D : Family a.n)
    (shift L J : ℕ) (hr : 2 ≤ a.r) (hL : shift < L) (hLJ : L ≤ J) (hJ : J ≤ v.g)
    (hidx : comparisonIndex a.r shift J ≤ v.K) (c : ℝ) (hc : 0 < c)
    (hsmall : ∀ j : ℕ, L ≤ j → v.p D j ≤ Real.exp (-(c * a.r)))
    (hpair : ∀ j ∈ Icc L J, v.p D j ≤
      16 * (a.r : ℝ)^4 * (v.reject D (comparisonIndex a.r shift j))^2)
    (hcases : ∀ j ∈ Icc L J,
      let l := comparisonIndex a.r shift j
      v.W j ≤ Real.exp (c * a.r / 8) * v.W (-(l : ℤ)) ∨
        (v.W j ≤ v.W 0 * Real.exp (v.ell * j) ∧
         v.W 0 ≤ v.W (-(l : ℤ)) * Real.exp (v.ell * j) ∧
         v.W j * v.p D j ≤ Real.exp (c * a.r / 2) * v.W 0 / (Real.exp (v.ell * j))^7))
    (hstep : ∀ j : ℕ, J ≤ j →
      v.W (j + 1 : ℕ) * v.p D (j + 1 : ℕ) ≤ (v.W j * v.p D j) / 2) :
    v.upper D (L - 1) ≤
      4 * (a.r : ℝ)^3 * Real.exp (-(c * a.r / 8)) *
        v.lowerMissing D (comparisonIndex a.r shift L) := by
  have h := upper_from_comparison_window v D shift L J hr hL hLJ hJ hidx
    (4 * (a.r : ℝ)^2 * Real.exp (-(c * a.r / 8))) (by positivity)
    (fun j hj => rank_compare_window_point v D c hc j (comparisonIndex a.r shift j)
      (hsmall j (mem_Icc.mp hj).1) (hpair j hj) (hcases j hj)) hstep
  convert h using 1
  ring

end WindowRanks
