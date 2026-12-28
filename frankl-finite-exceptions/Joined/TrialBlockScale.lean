module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

/-- Variance bound for both the marked block and the unused complement.
The contribution of the other block can be bounded by the population. -/
theorem trial_block_score_scale {α : Type*} [Fintype α]
    (l k : ℝ) (hl : 0 ≤ l) (hk : 0 ≤ k) (hm : 2 ≤ Fintype.card α)
    (hlk : l + k = Fintype.card α) (c : α → ℝ)
    (L η P : ℝ) (hL : 0 ≤ L) (hη : 0 < η) (hP : 0 < P)
    (hc : ∀ x, |c x| ≤ L) (hsize : (η*P)^2 ≤ l) :
    let m : ℝ := Fintype.card α
    Real.sqrt (l*k / (m*(m-1)) * (∑ x : α, c x ^ 2) / l^2) ≤
      2 * L / (η * P) := by
  intro m
  have hm' : 2 ≤ m := by dsimp only [m]; exact_mod_cast hm
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hsize
  have hsum : (∑ x : α, c x ^ 2) ≤ m * L ^ 2 := by
    calc
      _ ≤ ∑ _x : α, L ^ 2 := sum_le_sum fun x _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc x) 2
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hk' : k ≤ 4*(m-1) := by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ l*k / (m*(m-1)) * (m * L ^ 2) / l^2 := by gcongr
    _ = k / (m-1) * (L^2 / l) := by field_simp
    _ ≤ 4 * (L^2 / (η*P)^2) := by
      exact mul_le_mul ((div_le_iff₀ hm1).mpr hk')
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsize)
        (by positivity) (by norm_num)
    _ = _ := by rw [div_pow, mul_pow]; ring

end Window.Pairs
