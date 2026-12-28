module

public import Joined.WindowMerge.OrientationExponential
public import Joined.WindowMerge.PoolSquareBound

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]

abbrev PoolOrientationExponentialOrders (K : ℕ) (I O α : Type*) := PoolPositions K I O ≃ α

private theorem pair_left_swap (p : PoolOrientationExponentialOrders K I O α) (i j : Fin K) :
    ((pairSwap j).trans p) (leftPosition i) =
      if i = j then p (rightPosition i) else p (leftPosition i) := by
  by_cases h : i = j
  · subst i
    simp [pairSwap, leftPosition, rightPosition]
  · simp [pairSwap, leftPosition, rightPosition, h, Equiv.swap_apply_of_ne_of_ne]

private theorem pair_right_swap (p : PoolOrientationExponentialOrders K I O α) (i j : Fin K) :
    ((pairSwap j).trans p) (rightPosition i) =
      if i = j then p (leftPosition i) else p (rightPosition i) := by
  by_cases h : i = j
  · subst i
    simp [pairSwap, leftPosition, rightPosition]
  · simp [pairSwap, leftPosition, rightPosition, h, Equiv.swap_apply_of_ne_of_ne]

/-- Uniformly ordered labels give independent uniform orientations
conditional on the un-oriented pairs and the other labels. -/
theorem pool_order_product_symmetrize (S : Finset (Fin K))
    (w : PoolOrientationExponentialOrders K I O α → ℝ) (g : Fin K → α → α → ℝ)
    (hw : ∀ j ∈ S, ∀ p, w ((pairSwap j).trans p) = w p) :
    referenceMean (fun p => w p * ∏ j ∈ S, g j (p (leftPosition j)) (p (rightPosition j))) =
      referenceMean (fun p => w p * ∏ j ∈ S,
        (g j (p (leftPosition j)) (p (rightPosition j)) +
          g j (p (rightPosition j)) (p (leftPosition j)))/2) := by
  induction S using Finset.induction_on generalizing w with
  | empty => simp
  | @insert j S hj ih =>
    let avg (p : PoolOrientationExponentialOrders K I O α) := (g j (p (leftPosition j)) (p (rightPosition j)) +
      g j (p (rightPosition j)) (p (leftPosition j)))/2
    let rest (p : PoolOrientationExponentialOrders K I O α) := ∏ i ∈ S, g i (p (leftPosition i)) (p (rightPosition i))
    let f (p : PoolOrientationExponentialOrders K I O α) := w p * (g j (p (leftPosition j)) (p (rightPosition j))*rest p)
    let w' (p : PoolOrientationExponentialOrders K I O α) := w p * avg p
    have hr (p : PoolOrientationExponentialOrders K I O α) : rest ((pairSwap j).trans p) = rest p := by
      apply Finset.prod_congr rfl
      intro i hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [pair_left_swap, pair_right_swap, hij, ite_false]
    have hsym : f+(fun p => f ((pairSwap j).trans p)) = (2 : ℝ) • (fun p => w' p * rest p) := by
      funext p
      simp only [f, w', avg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr,
        hw j (Finset.mem_insert_self j S) p, pair_left_swap, pair_right_swap, ite_true]
      ring
    have havg := congrArg (referenceMean (K := K) (I := I) (O := O) (α := α)) hsym
    rw [map_add, ← reference_mean_pos_reindex (pairSwap j) f, map_smul, smul_eq_mul] at havg
    have hmean : referenceMean f = referenceMean (fun p => w' p * rest p) := by linarith
    simp only [Finset.prod_insert hj]
    change referenceMean f = _
    rw [hmean, ih w' (fun i hi p => ?_)]
    · congr 1
      funext p
      exact mul_assoc _ _ _
    · have hji : j ≠ i := fun h => hj (h ▸ hi)
      simp only [w', avg, hw i (Finset.mem_insert_of_mem hi) p, pair_left_swap, pair_right_swap, hji, ite_false]

end
end WindowMerge
