module

public import Joined.DesignationSquare
public import Joined.NodePoolChernoff

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_square_exception {m N k l : ℕ} (hk : k ≤ m) (hl : l ≤ N)
    (c : Fin m → ℝ) (d : Fin N → ℝ) (C t : ℝ) (hc : 0 < C)
    (hC : ∀ x, |c x| ≤ C) (hD : ∀ x, |d x| ≤ C)
    (hm : (k:ℝ)/m*(∑ x, c x^2) + (l:ℝ)/N*(∑ x, d x^2) ≤ t/4) :
    density (productSlice m N k l)
      (fun X => t < (∑ x ∈ X.1, c x^2) + ∑ x ∈ X.2, d x^2) ≤
      Real.exp (-t/(2*C^2)) := by
  let S := productSlice m N k l
  let E := S.filter (fun X => t < (∑ x ∈ X.1, c x^2) + ∑ x ∈ X.2, d x^2)
  let z {a : ℕ} (f : Fin a → ℝ) (x : Fin a) := f x ^ 2 - labelAverage univ (fun i => f i ^ 2)
  have hz {a j : ℕ} (f : Fin a → ℝ) (X : Row a) (hx : X ∈ slice a j) :
      ∑ x ∈ X, z f x = (∑ x ∈ X, f x^2) - (j:ℝ)/a*(∑ x, f x^2) := by
    simp only [z,labelAverage,sum_sub_distrib,sum_const,nsmul_eq_mul,
      (mem_powersetCard.mp hx).2,card_univ,Fintype.card_fin]
    ring
  obtain ⟨h₁,h₂,h₃⟩ := designation_centered_square univ c C hc.le (fun x _ => hC x)
  obtain ⟨g₁,g₂,g₃⟩ := designation_centered_square univ d C hc.le (fun x _ => hD x)
  have hp : |(C^2)⁻¹| * C^2 ≤ 1 := by rw [abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]
  have he (X : RowPair m N) (hx : X ∈ S) (h : X ∈ E) :
      (C^2)⁻¹*(3*t/4) ≤ (C^2)⁻¹*((∑ x ∈ X.1, z c x) + ∑ x ∈ X.2, z d x) := by
    rw [hz c _ (mem_product.mp hx).1,hz d _ (mem_product.mp hx).2]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm,(mem_filter.mp h).2]) (by positivity)
  have ht := node_pool_chernoff hk hl (z c) (z d) (C^2) _ _ h₁ g₁
    (fun x => h₂ x (mem_univ _)) (fun x => g₂ x (mem_univ _)) hp E he
  have hh : density S (· ∈ E) = (E.card:ℝ)/S.card := by
    rw [density,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
  change (E.card:ℝ)/S.card ≤ _
  rw [← hh]
  apply ht.trans
  rw [Real.exp_le_exp]
  have hv : (k:ℝ)/m*(∑ x, z c x^2) + (l:ℝ)/N*(∑ x, z d x^2) ≤ C^2*(t/4) := by
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity))
      (mul_le_mul_of_nonneg_left g₃ (by positivity)))
    nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg C)]
  apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hv (by positivity)) le_rfl)
  field_simp
  linarith

end Window.Pairs
