module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.PoolDrift

@[expose] public section

open scoped BigOperators
namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]

/-- The independent orientation flips make distinct odd terms orthogonal.
The comparison term may depend on all unoriented pairs. -/
theorem reference_odd_slot_square (S : Finset (Fin K))
    (h : Fin K → (PoolPositions K I O ≃ α) → ℝ)
    (q : (PoolPositions K I O ≃ α) → ℝ)
    (hh : ∀ j i p, h j ((pairSwap i).trans p) = if i = j then -h j p else h j p)
    (hq : ∀ i p, q ((pairSwap i).trans p) = q p) :
    referenceMean (fun p => (q p + ∑ j ∈ S, h j p)^2) =
      referenceMean (fun p => (q p)^2) +
        ∑ j ∈ S, referenceMean (fun p => (h j p)^2) := by
  let f (i j : Fin K) (p : PoolPositions K I O ≃ α) := h i p*h j p
  have hcross (i j : Fin K) (hij : i ≠ j) : referenceMean (f i j) = 0 := by
    have hflip : (fun p => f i j ((pairSwap i).trans p)) = -f i j := by
      funext p
      simp [f, Pi.neg_apply, hh, hij]
    have he := reference_mean_pos_reindex (pairSwap i) (f i j)
    rw [hflip, map_neg] at he
    linarith
  let b (i : Fin K) (p : PoolPositions K I O ≃ α) := (2*q p)*h i p
  have hb (i : Fin K) : referenceMean (b i) = 0 := by
    have hflip : (fun p => b i ((pairSwap i).trans p)) = -b i := by
      funext p
      simp [b, Pi.neg_apply, hq, hh]
    have he := reference_mean_pos_reindex (pairSwap i) (b i)
    rw [hflip, map_neg] at he
    linarith
  have hsplit :
      (fun p => (q p + ∑ j ∈ S, h j p)^2) =
      (fun p => (q p)^2) + (∑ i ∈ S, b i) + ∑ i ∈ S, ∑ j ∈ S, f i j := by
    funext p
    simp only [Pi.add_apply, Finset.sum_apply, b, f, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    ring
  rw [hsplit]
  simp only [map_add, map_sum, hb, Finset.sum_const_zero, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => hcross i j hj.symm)]
  simp only [f, pow_two]

/-- The even and odd parts of the forward conditional mean have zero
cross term under the uniformly ordered reference law. -/
theorem reference_forward_orientation_square (S : Finset (Fin K)) (v g : α → ℝ)
    (m : ℝ) :
    referenceMean (fun p : PoolPositions K I O ≃ α =>
      (2*(∑ j ∈ S, max (poolSlot v j.val p) 0 * poolSlot g j.val p)-m)^2) =
      referenceMean (fun p : PoolPositions K I O ≃ α =>
        ((∑ j ∈ S, poolSlot v j.val p * poolSlot g j.val p)-m)^2) +
      ∑ j ∈ S, referenceMean (fun p : PoolPositions K I O ≃ α =>
        (poolSlot v j.val p)^2 * (poolSlot g j.val p)^2) := by
  let h (j : Fin K) (p : PoolPositions K I O ≃ α) :=
    |poolSlot v j.val p| * poolSlot g j.val p
  let q (p : PoolPositions K I O ≃ α) :=
    (∑ j ∈ S, poolSlot v j.val p * poolSlot g j.val p)-m
  have hh : ∀ j i p, h j ((pairSwap i).trans p) = if i = j then -h j p else h j p := by
    intro j i p
    by_cases he : i = j
    · subst i
      simp [h, pairSwap_slot]
    · simp [h, pairSwap_slot, he, Fin.val_injective.ne (Ne.symm he)]
  have hq : ∀ i p, q ((pairSwap i).trans p) = q p := by
    intro i p
    unfold q
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : i = j
    · subst i
      simp [pairSwap_slot]
    · simp [pairSwap_slot, Fin.val_injective.ne (Ne.symm he)]
  have heq :
      (fun p : PoolPositions K I O ≃ α =>
        (2*(∑ j ∈ S, max (poolSlot v j.val p) 0 * poolSlot g j.val p)-m)^2) =
        fun p => (q p + ∑ j ∈ S, h j p)^2 := by
    funext p
    unfold q
    rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib, Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    have hmax (x : ℝ) : 2*max x 0 = x+|x| := by
      rcases le_total x 0 with hx | hx
      · simp [max_eq_right hx, abs_of_nonpos hx]
      · rw [max_eq_left hx, abs_of_nonneg hx]
        ring
    dsimp [h]
    rw [← mul_assoc, hmax, add_mul]
  rw [heq, reference_odd_slot_square S h q hh hq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [h, mul_pow, sq_abs]

end
end WindowMerge
