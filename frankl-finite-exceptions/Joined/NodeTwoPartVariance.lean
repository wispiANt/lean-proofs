module

public import Joined.NodeRowVariance
public import Joined.Tree.PoolConditioning

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_two_part_variance {m N k l b : ℕ} (U : RowPair m N)
    (c : Fin m → ℝ) (d : Fin N → ℝ)
    (hk : 0 < k) (hl : 0 < l) (hb : 2 ≤ b) (hU : U ∈ productSlice m N (b*k) (b*l)) :
    let T (X : RowPair m N) := (∑ x ∈ X.1, c x) + ∑ y ∈ X.2, d y
    (𝔼 X ∈ U.1.powersetCard k ×ˢ U.2.powersetCard l, (T X - T U/(b:ℝ))^2) ≤
      2*((∑ x ∈ U.1, c x ^ 2) + ∑ y ∈ U.2, d y ^ 2)/(b:ℝ) := by
  intro T
  have h₁ := (mem_powersetCard.mp (mem_product.mp hU).1).2
  have h₂ := (mem_powersetCard.mp (mem_product.mp hU).2).2
  have hX : (U.1.powersetCard k).Nonempty := powersetCard_nonempty.mpr
    (by rw [h₁]; exact Nat.le_mul_of_pos_left _ (by omega))
  have hY : (U.2.powersetCard l).Nonempty := powersetCard_nonempty.mpr
    (by rw [h₂]; exact Nat.le_mul_of_pos_left _ (by omega))
  let f (X : Row m) := (∑ x ∈ X, c x) - (∑ x ∈ U.1, c x)/(b:ℝ)
  let g (Y : Row N) := (∑ x ∈ Y, d x) - (∑ x ∈ U.2, d x)/(b:ℝ)
  have he (X : RowPair m N) : T X - T U/(b:ℝ) = f X.1 + g X.2 := by unfold T f g; ring
  simp_rw [he]
  calc
    _ ≤ 𝔼 X ∈ U.1.powersetCard k ×ˢ U.2.powersetCard l, 2*(f X.1 ^ 2 + g X.2 ^ 2) :=
      expect_le_expect fun X _ => by nlinarith [sq_nonneg (f X.1 - g X.2)]
    _ = 2*((𝔼 X ∈ U.1.powersetCard k, f X ^ 2) + 𝔼 Y ∈ U.2.powersetCard l, g Y ^ 2) := by
      rw [← mul_expect,expect_add_distrib,expect_product,expect_product]
      simp only [expect_const hY,expect_const hX]
    _ ≤ _ := by
      rw [mul_div_assoc,add_div]
      exact mul_le_mul_of_nonneg_left (add_le_add (node_row_variance U.1 c k b hk hb h₁)
        (node_row_variance U.2 d l b hl hb h₂)) (by norm_num)

end Window.Pairs
