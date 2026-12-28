module

public import Joined.FiniteHistoryCorrelation

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- An earlier bounded history test can be paired with the full
change along any later interval at the sum of the predictable drift
costs. -/
theorem finite_history_path_correlation {Ω H : Type*} [Fintype Ω] [Fintype H]
    (w : Ω → ℝ) (X : ℕ → Ω → ℝ) (hist : ℕ → Ω → H) (g : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hg : ∀ x, |g x| ≤ 1)
    (i n : ℕ) (b : ℕ → ℝ)
    (hMeas : ∀ j < n, ∀ x y, hist (i+j) x = hist (i+j) y → g x = g y)
    (hDrift : ∀ j < n, ∑ x, w x*|finiteHistoryAverage w
      (fun x => X (i+j+1) x-X (i+j) x) (hist (i+j)) x| ≤ b j) :
    |∑ x, w x*g x*(X (i+n) x-X i x)| ≤ ∑ j ∈ range n, b j := by
  classical
  let A (j : ℕ) := ∑ x, w x*g x*(X (i+j+1) x-X (i+j) x)
  have hA : ∀ j < n, |A j| ≤ b j := by
    intro j hj
    let q (y : H) := if h : ∃ x, hist (i+j) x = y then g h.choose else 0
    have hq (x : Ω) : q (hist (i+j) x) = g x := by
      let h : ∃ y, hist (i+j) y = hist (i+j) x := ⟨x,rfl⟩
      unfold q
      rw [dif_pos h]
      exact hMeas j hj _ _ h.choose_spec
    have hq₀ (y : H) : |q y| ≤ 1 := by
      unfold q
      split_ifs with h
      · exact hg h.choose
      · norm_num
    have H := finite_history_bounded_correlation w (fun x => X (i+j+1) x-X (i+j) x)
      (hist (i+j)) hw q hq₀
    simp only [hq] at H
    exact H.trans (hDrift j hj)
  have hSum (m : ℕ) (x : Ω) :
      (∑ j ∈ range m, (X (i+j+1) x-X (i+j) x)) = X (i+m) x-X i x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih]
      change X (i+m) x-X i x+(X (i+m+1) x-X (i+m) x) = X (i+(m+1)) x-X i x
      rw [← Nat.add_assoc]
      ring
  have he : (∑ x, w x*g x*(X (i+n) x-X i x)) = ∑ j ∈ range n, A j := by
    simp only [← hSum, mul_sum,A]
    exact sum_comm
  rw [he]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => hA j (mem_range.mp hj))

end WindowRanks
