module

public import Joined.ClippedCutoff

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem weighted_joint_from_cutoffs {Ω : Type*} [Fintype Ω]
    (Q : Finset (ℤ × ℤ)) (lo hi : ℤ)
    (hSum : ∀ x y : ℤ, x ∈ Icc lo hi → y ∈ Icc lo hi →
      (∑ p ∈ Q, if p.1 ≤ x ∧ p.2 ≤ y then (1 : ℝ) else 0) = ((x : ℝ)-lo)*((y : ℝ)-lo))
    (w : Ω → ℝ) (X Y : Ω → ℤ)
    (hx : ∀ o, X o ∈ Icc lo hi) (hy : ∀ o, Y o ∈ Icc lo hi) :
      (∑ p ∈ Q, ∑ o, w o*(if p.1 ≤ X o ∧ p.2 ≤ Y o then (1 : ℝ) else 0)) =
        (∑ o, w o*((X o : ℝ)*(Y o : ℝ)))-
          (lo : ℝ)*(∑ o, w o*(X o : ℝ))-
          (lo : ℝ)*(∑ o, w o*(Y o : ℝ))+(lo : ℝ)^2*(∑ o, w o) := by
    rw [sum_comm]
    simp only [← mul_sum,hSum _ _ (hx _) (hy _)]
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)

private theorem weighted_pair_square_expand {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (X Y : Ω → ℤ) :
      (∑ o, w o*((X o : ℝ)+(Y o : ℝ))^2) =
        (∑ o, w o*(X o : ℝ)^2) + (∑ o, w o*(Y o : ℝ)^2)+
          2*(∑ o, w o*((X o : ℝ)*(Y o : ℝ))) := by
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)

/-- The square moments of two bounded cutoff pairs with the same
marginals differ by twice the sum of their joint survival differences. -/
theorem cutoff_pair_square_difference {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (w : Ω → ℝ) (v : Λ → ℝ) (X Y : Ω → ℤ) (A B : Λ → ℤ) (lo hi : ℤ)
    (hX : ∀ o, X o ∈ Icc lo hi) (hY : ∀ o, Y o ∈ Icc lo hi)
    (hA : ∀ o, A o ∈ Icc lo hi) (hB : ∀ o, B o ∈ Icc lo hi)
    (hw : ∑ o, w o = ∑ o, v o)
    (hMeanX : (∑ o, w o*(X o : ℝ)) = ∑ o, v o*(A o : ℝ))
    (hMeanY : (∑ o, w o*(Y o : ℝ)) = ∑ o, v o*(B o : ℝ))
    (hSqX : (∑ o, w o*(X o : ℝ)^2) = ∑ o, v o*(A o : ℝ)^2)
    (hSqY : (∑ o, w o*(Y o : ℝ)^2) = ∑ o, v o*(B o : ℝ)^2) :
    let Q := Ioc lo hi ×ˢ Ioc lo hi
    (∑ o, w o*((X o : ℝ)+(Y o : ℝ))^2) -
      (∑ o, v o*((A o : ℝ)+(B o : ℝ))^2) =
      2*∑ p ∈ Q,
        ((∑ o, w o*(if p.1 ≤ X o ∧ p.2 ≤ Y o then (1 : ℝ) else 0))-
          ∑ o, v o*(if p.1 ≤ A o ∧ p.2 ≤ B o then (1 : ℝ) else 0)) := by
  intro Q
  have hSum (x y : ℤ) (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) :
      (∑ p ∈ Q, if p.1 ≤ x ∧ p.2 ≤ y then (1 : ℝ) else 0) =
        ((x : ℝ)-lo)*((y : ℝ)-lo) := by
    rw [sum_product]
    simp_rw [show ∀ i j : ℤ, (if i ≤ x ∧ j ≤ y then (1 : ℝ) else 0) =
        (if i ≤ x then 1 else 0)*(if j ≤ y then 1 else 0) from
        fun i j => by by_cases ha : i ≤ x <;> by_cases hb : j ≤ y <;> simp [ha,hb],
      ← mul_sum,← sum_mul]
    have hx' := cutoff_as_survival_sum lo hi x (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
    have hy' := cutoff_as_survival_sum lo hi y (mem_Icc.mp hy).1 (mem_Icc.mp hy).2
    congr 1 <;> linarith only [hx',hy']
  rw [sum_sub_distrib,weighted_joint_from_cutoffs Q lo hi hSum w X Y hX hY,
    weighted_joint_from_cutoffs Q lo hi hSum v A B hA hB,hw,hMeanX,hMeanY]
  rw [weighted_pair_square_expand w X Y,weighted_pair_square_expand v A B,hSqX,hSqY]
  ring

end WindowRanks
