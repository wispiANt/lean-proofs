module
public import FangHuang.Definitions

@[expose] public section
namespace FangHuang
open Finset

variable {n : ℕ}

/-- The truncated linear kernel with threshold t. -/
noncomputable def truncCost (t i : ℕ) : ℝ := ↑(min i t : ℕ)

/-- Decompose a concave monotone kernel using the drops in its discrete slope.
The slope past n is set to zero, so the last term includes the linear part. -/
theorem trunc_decomposition (a : ℕ → ℝ)
    (hm : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j)
    (hc : ∀ i, i + 2 ≤ n → a i + a (i + 2) ≤ 2 * a (i + 1)) :
    ∃ w : ℕ → ℝ, (∀ t, 0 ≤ w t) ∧
      ∀ i ≤ n, a i = a 0 + ∑ t ∈ range n, w t * truncCost (t+1) i := by
  let d := fun t => if t < n then a (t+1) - a t else 0
  refine ⟨fun t => d t - d (t+1), ?_, ?_⟩
  · intro t
    by_cases h : t < n
    · by_cases h' : t+1 < n
      · simp only [d, ite_eq_left h, ite_eq_left h']
        linarith [hc t h']
      · simp only [d, ite_eq_left h, ite_eq_right h', sub_zero]
        exact sub_nonneg.mpr (hm t (t+1) (by omega) h)
    · simp [d, h, show ¬ t+1 < n by omega]
  · intro i hi
    let f := fun t => a (min i t) - d t * truncCost t i
    have step (t : ℕ) (ht : t ∈ range n) :
        (d t - d (t+1)) * truncCost (t+1) i = f (t+1) - f t := by
      by_cases h : i ≤ t
      · simp only [f, truncCost, min_eq_left h, min_eq_left (show i ≤ t+1 by omega)]
        ring
      · have hd : d t = a (t+1) - a t := ite_eq_left (mem_range.mp ht)
        simp only [f, truncCost, min_eq_right (show t ≤ i by omega),
          min_eq_right (show t+1 ≤ i by omega), hd, Nat.cast_add, Nat.cast_one]
        ring
    rw [sum_congr rfl step, sum_range_sub]
    simp [f, truncCost, d, min_eq_left hi]

private theorem trunc_cost_sum (a w : ℕ → ℝ) (F : Finset (Vertex n))
    (he : ∀ i ≤ n, a i = a 0 + ∑ t ∈ range n, w t * truncCost (t+1) i) :
    cost a F = (F.card : ℝ) * (F.card * a 0) + ∑ t ∈ range n, w t * cost (truncCost (t+1)) F := by
  have e (x y : Vertex n) := he (hammingDist x y) (by
    simpa [hammingDist] using card_filter_le (univ : Finset (Fin n)) (fun i => x i ≠ y i))
  unfold cost
  simp only [e, sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
  congr 1
  rw [sum_comm (s := range n)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem cost_le_of_trunc (a : ℕ → ℝ)
    (hm : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j)
    (hc : ∀ i, i + 2 ≤ n → a i + a (i + 2) ≤ 2 * a (i + 1))
    (F C : Finset (Vertex n)) (hcard : F.card = C.card)
    (h : ∀ t, 1 ≤ t → t ≤ n → cost (truncCost t) C ≤ cost (truncCost t) F) :
    cost a C ≤ cost a F := by
  obtain ⟨w, hw, he⟩ := trunc_decomposition a hm hc
  rw [trunc_cost_sum a w C he, trunc_cost_sum a w F he, hcard]
  exact add_le_add_right (sum_le_sum fun t ht =>
    mul_le_mul_of_nonneg_left (h (t+1) (by omega) (mem_range.mp ht)) (hw t)) _

end FangHuang
