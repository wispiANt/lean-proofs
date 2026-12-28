module

public import Joined.NodeStep

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_moment_transfer (l h : ℤ) (p z : ℤ → ℝ) (S H T : ℝ)
    (hS : 1 ≤ S) (hT : 0 ≤ T) (hcount : ((Ioc l h).card:ℝ)*T ≤ 1)
    (h₁ : ∑ i ∈ Ioc l h, p i * nodeStep 16 i ≤ H*S^16)
    (h₂ : ∑ i ∈ Ioc l h, p i * nodeStep 32 i ≤ H*S^32)
    (hz : ∀ i ∈ Ioc l h, 0 ≤ p i ∧ z i ≤ p i + Real.sqrt (p i)*Real.sqrt T) :
    ∑ i ∈ Ioc l h, z i * nodeStep 16 i ≤ (2*H+1)*S^16 := by
  have hs : 0 < S^16 := by positivity
  have bound (i) (hi : i ∈ Ioc l h) : z i * nodeStep 16 i ≤
      p i * nodeStep 16 i + p i * nodeStep 32 i / S^16 + T*S^16 := by
    obtain ⟨hp,hu⟩ := hz i hi
    have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ nodeStep 16 i from abs_nonneg _)
    have hb : Real.sqrt (p i)*Real.sqrt T * nodeStep 16 i ≤
        p i * nodeStep 32 i / S^16 + T*S^16 := by
      rw [← sub_le_iff_le_add,le_div_iff₀ hs]
      have hu' := sq_nonneg (Real.sqrt (p i)*nodeStep 16 i - Real.sqrt T*S^16)
      rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hT] at hu'
      have he := mul_le_mul_of_nonneg_left (node_step i).1 hp
      linarith [mul_nonneg hp (sq_nonneg (nodeStep 16 i)),mul_nonneg hT (sq_nonneg (S^16))]
    linarith
  apply (sum_le_sum bound).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]
  have h₃ : (∑ i ∈ Ioc l h, p i * nodeStep 32 i)/S^16 ≤ H*S^16 := by
    rw [div_le_iff₀ hs,mul_assoc,← pow_add];exact h₂
  linarith [mul_le_mul_of_nonneg_right hcount hs.le]

end Window.Pairs
