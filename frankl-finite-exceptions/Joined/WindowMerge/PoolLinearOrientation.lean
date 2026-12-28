module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Joined.WindowMerge.PoolOrientationExponential

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]

abbrev PoolLinearOrientationOrders (K : ℕ) (I O α : Type*) := PoolPositions K I O ≃ α

section

omit [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]

def orderedPoolScore (v : α → ℝ) (p : PoolLinearOrientationOrders K I O α) : ℝ :=
  (∑ j : Fin K, v (p (leftPosition j))) + ∑ i : I, v (p (Sum.inl (Sum.inr i)))

def unmarkedPoolScore (S : Finset (Fin K)) (v : α → ℝ) (p : PoolLinearOrientationOrders K I O α) : ℝ :=
  (∑ j ∈ Finset.univ \ S, v (p (leftPosition j))) + ∑ i : I, v (p (Sum.inl (Sum.inr i)))

def orderedPoolMidpoint (S : Finset (Fin K)) (v : α → ℝ) (p : PoolLinearOrientationOrders K I O α) : ℝ :=
  unmarkedPoolScore S v p + ∑ j ∈ S, (v (p (leftPosition j)) + v (p (rightPosition j)))/2

def orderedPairEnergy (S : Finset (Fin K)) (v : α → ℝ) (p : PoolLinearOrientationOrders K I O α) : ℝ :=
  ∑ j ∈ S, (v (p (leftPosition j)) - v (p (rightPosition j)))^2

private theorem pool_score_split (S : Finset (Fin K)) (v : α → ℝ) (p : PoolLinearOrientationOrders K I O α) :
    orderedPoolScore v p = unmarkedPoolScore S v p + ∑ j ∈ S, v (p (leftPosition j)) := by
  unfold orderedPoolScore unmarkedPoolScore
  have hs := Finset.sum_sdiff (Finset.subset_univ S) (f := fun j => v (p (leftPosition j)))
  linarith only [hs]

end

omit [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] in
theorem ordered_pool_score_eq (v : α → ℝ) (p : PoolLinearOrientationOrders K I O α) :
    orderedPoolScore v p = ∑ i ∈ referencePool p, v i := by
  unfold referencePool orderedPoolScore
  rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective (p.injective h)), Fintype.sum_sum_type]
  rfl

omit [Fintype O] [Fintype α] [DecidableEq α] in
private theorem unmarked_pool_score_swap (S : Finset (Fin K)) (v : α → ℝ)
    (j : Fin K) (hj : j ∈ S) (p : PoolLinearOrientationOrders K I O α) :
    unmarkedPoolScore S v ((pairSwap j).trans p) = unmarkedPoolScore S v p := by
  unfold unmarkedPoolScore
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ j := fun h => (Finset.mem_sdiff.mp hi).2 (h.symm ▸ hj)
    simp [pairSwap, leftPosition, Equiv.swap_apply_of_ne_of_ne, hne]

theorem ref_exponential_mono (a b : PoolLinearOrientationOrders K I O α → ℝ) (h : ∀ p, a p ≤ b p) :
    referenceMean a ≤ referenceMean b := by
  change (∑ p, (1 : ℝ)*a p)/_ ≤ (∑ p, (1 : ℝ)*b p)/_
  simp only [one_mul]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (Nat.cast_nonneg _)

def orientationFactor (v : α → ℝ) (c θ : ℝ) (x y : α) : ℝ :=
  (1+c*(v x-v y))*Real.exp (θ*v x)

private theorem tilted_pool_orientation_average (S : Finset (Fin K)) (v : α → ℝ) (c θ : ℝ) :
    referenceMean (fun p : PoolLinearOrientationOrders K I O α => Real.exp (θ*orderedPoolScore v p) *
      ∏ j ∈ S, (1+c*(v (p (leftPosition j))-v (p (rightPosition j))))) =
      referenceMean (fun p : PoolLinearOrientationOrders K I O α => Real.exp (θ*unmarkedPoolScore S v p) *
        ∏ j ∈ S, (orientationFactor v c θ (p (leftPosition j)) (p (rightPosition j)) +
          orientationFactor v c θ (p (rightPosition j)) (p (leftPosition j)))/2) := by
  rw [← pool_order_product_symmetrize S _
    (fun _ => orientationFactor v c θ) (fun j hj p => by rw [unmarked_pool_score_swap S v j hj p])]
  congr 1
  funext p
  rw [pool_score_split S v p, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
  simp only [orientationFactor, Finset.prod_mul_distrib]
  ring

/-- The uniform midpoint is less dispersed than the uniform score in the
exponential tests used in §12.3. -/
theorem ordered_pool_midpoint_exp (S : Finset (Fin K)) (v : α → ℝ) (θ : ℝ) :
    referenceMean (fun p : PoolLinearOrientationOrders K I O α => Real.exp (θ*orderedPoolMidpoint S v p)) ≤
      referenceMean (fun p : PoolLinearOrientationOrders K I O α => Real.exp (θ*orderedPoolScore v p)) := by
  have h := tilted_pool_orientation_average (I := I) (O := O) S v 0 θ
  simp only [zero_mul, add_zero, Finset.prod_const_one, mul_one] at h
  rw [h]
  refine ref_exponential_mono _ _ fun p => ?_
  rw [orderedPoolMidpoint, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  refine Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) (fun j _ => ?_)
  let x := θ*v (p (leftPosition j))
  let y := θ*v (p (rightPosition j))
  have hJ := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ)+1/2=1)
  simp only [orientationFactor, zero_mul, add_zero, one_mul]
  convert hJ using 2 <;> dsimp [x,y] <;> ring

/-- The tilted exponential moment factors into the uniform midpoint and
the squared-gap term, with the exact drift included in its coefficient. -/
theorem ordered_pool_tilted_exp (S : Finset (Fin K)) (v : α → ℝ) (c θ : ℝ)
    (hc : ∀ x y, |c*(v x-v y)| ≤ 1) (hθ : ∀ x y, |θ*(v x-v y)| ≤ 1) :
    referenceMean (fun p : PoolLinearOrientationOrders K I O α => Real.exp (θ*orderedPoolScore v p) *
      ∏ j ∈ S, (1+c*(v (p (leftPosition j))-v (p (rightPosition j))))) ≤
      referenceMean (fun p : PoolLinearOrientationOrders K I O α => Real.exp (θ*orderedPoolMidpoint S v p +
        (θ*c/2+θ^2/4)*orderedPairEnergy S v p)) := by
  rw [tilted_pool_orientation_average]
  refine ref_exponential_mono _ _ fun p => ?_
  unfold orderedPoolMidpoint orderedPairEnergy
  rw [mul_add, add_assoc, Real.exp_add]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · dsimp only [orientationFactor]
    have h₁ := (abs_le.mp (hc (p (leftPosition j)) (p (rightPosition j)))).1
    have h₂ := (abs_le.mp (hc (p (rightPosition j)) (p (leftPosition j)))).1
    exact div_nonneg (add_nonneg (mul_nonneg (by linarith) (Real.exp_nonneg _))
      (mul_nonneg (by linarith) (Real.exp_nonneg _))) (by norm_num)
  · exact tilted_pair_exp _ _ c θ (hc _ _) (hθ _ _)

end
end WindowMerge
