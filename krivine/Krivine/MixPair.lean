module
public import Krivine.MixLimit

@[expose] public section

namespace Krivine.Mix
open Filter Topology Finset

theorem weight_nonneg {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (N : ℕ) (ij : ℕ × ℕ) : 0 ≤ weight x y N ij :=
  mul_nonneg (mass_nonneg hx N ij.1) (mass_nonneg hy N ij.2)

theorem weight_sum (x y : ℝ) (N : ℕ) :
    ∑ ij ∈ support N, weight x y N ij = 1 := by
  unfold support weight
  rw [sum_product, ← sum_mul_sum, normalized, normalized, one_mul]

theorem node_mem {N : ℕ} {ij : ℕ × ℕ} (hij : ij ∈ support N) :
    node N ij ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hi, hj⟩ := mem_product.mp hij
  have ha : (ij.1:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  have hb : (ij.2:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  unfold node
  refine ⟨by positivity, ?_⟩
  rcases N.eq_zero_or_pos with h | h
  · simp [h]
  · have hn : 0 < (N:ℝ) := by positivity
    exact (mul_le_mul ((div_le_one hn).mpr ha) ((div_le_one hn).mpr hb) (by positivity) (by norm_num)).trans_eq (one_mul _)

theorem node_pow_sum (x y : ℝ) (k N : ℕ) :
    ∑ ij ∈ support N, weight x y N ij * node N ij ^ k =
      moment x k N * moment y k N := by
  unfold support weight node moment
  rw [sum_product, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mul_pow]
  ring

theorem node_mean (x y : ℝ) {N : ℕ} (hN : 0 < N) :
    ∑ ij ∈ support N, weight x y N ij * node N ij = x*y := by
  simpa only [pow_one, mean x hN, mean y hN] using node_pow_sum x y 1 N

theorem node_limit (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    Tendsto (fun N => ∑ ij ∈ support N, weight x y N ij * node N ij ^ k) atTop
      (𝓝 (limitMoment x k * limitMoment y k)) := by
  simp only [node_pow_sum]
  exact (moment_limit x hx k).mul (moment_limit y hy k)

end Krivine.Mix
