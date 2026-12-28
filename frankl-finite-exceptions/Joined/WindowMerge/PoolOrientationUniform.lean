module

public import Mathlib.Data.Fintype.Pi
public import Joined.WindowMerge.ExchangePoolScore
public import Joined.WindowMerge.PoolDrift

@[expose] public section

open scoped BigOperators
namespace WindowMerge

noncomputable section

def swapSlots {K : ℕ} {I O : Type*} (b : Fin K → Bool) :
    PoolPositions K I O → PoolPositions K I O
  | Sum.inl (Sum.inl j) => if b j = true then Sum.inr (Sum.inl j) else Sum.inl (Sum.inl j)
  | Sum.inl (Sum.inr i) => Sum.inl (Sum.inr i)
  | Sum.inr (Sum.inl j) => if b j = true then Sum.inl (Sum.inl j) else Sum.inr (Sum.inl j)
  | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr i)

theorem swapSlots_involutive {K : ℕ} {I O : Type*} (b : Fin K → Bool) :
    Function.Involutive (swapSlots (I := I) (O := O) b) := by
  intro x
  rcases x with (j | i) | (j | o)
  · by_cases h : b j = true <;> simp [swapSlots, h]
  · rfl
  · by_cases h : b j = true <;> simp [swapSlots, h]
  · rfl

/-- Exchanging a fixed set of disjoint slots acts by a permutation on the
full ordered reference. -/
def poolMarkPerm {K : ℕ} {I O : Type*} (b : Fin K → Bool) :
    Equiv.Perm (PoolPositions K I O) :=
  (swapSlots_involutive (I := I) (O := O) b).toPerm _

theorem reference_pool_after_mark_perm {K : ℕ} {I O α : Type*}
    [Fintype I] [DecidableEq α] (b : Fin K → Bool) (p : PoolPositions K I O ≃ α) :
    referencePool ((poolMarkPerm b).trans p) = exchangedPool b p := by
  unfold referencePool exchangedPool
  congr 1
  funext i
  cases i <;> rfl

private def exchangeLow (x : Bool) : Equiv.Perm Bool :=
  if x = true then Equiv.swap false true else Equiv.refl Bool

private theorem exchangeLow_apply (x y : Bool) :
    exchangeLow x y = decide (y ≠ x) := by
  cases x <;> cases y <;> decide

/-- Reading the initial orientations as independent fair low/high choices
leaves the ordered reference law uniform. -/
theorem reference_initial_orientation_uniform {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    [Nonempty (PoolPositions K I O ≃ α)] (S : Finset (Fin K))
    (v : α → ℝ) (H : (PoolPositions K I O ≃ α) → ℝ) :
    referenceMean (fun p : PoolPositions K I O ≃ α =>
      (∑ b : S → Bool, H ((poolMarkPerm (extendPoolMarks S (fun j =>
        decide (b j ≠ decide (poolSlot v j.val.val p ≤ 0))))).trans p)) /
        (Fintype.card (S → Bool) : ℝ)) = referenceMean H := by
  classical
  let F (b : S → Bool) (p : PoolPositions K I O ≃ α) :=
    H ((poolMarkPerm (extendPoolMarks S b)).trans p)
  have hp (p : PoolPositions K I O ≃ α) :
      (∑ b : S → Bool, H ((poolMarkPerm (extendPoolMarks S (fun j =>
        decide (b j ≠ decide (poolSlot v j.val.val p ≤ 0))))).trans p)) =
        ∑ b : S → Bool, F b p := by
    let e : Equiv.Perm (S → Bool) := Equiv.piCongrRight fun j =>
      exchangeLow (decide (poolSlot v j.val.val p ≤ 0))
    apply Fintype.sum_equiv e
    intro b
    have he :
        (fun j : S => decide (b j ≠ decide (poolSlot v j.val.val p ≤ 0))) = e b := by
      funext j
      exact (exchangeLow_apply _ _).symm
    rw [he]
  simp_rw [hp]
  have hfun : (fun p => (∑ b, F b p)/(Fintype.card (S → Bool) : ℝ)) =
      ((Fintype.card (S → Bool) : ℝ)⁻¹) • ∑ b, F b := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, div_eq_mul_inv, mul_comm]
  rw [hfun, map_smul, map_sum, smul_eq_mul]
  have hm (b : S → Bool) : referenceMean (F b) = referenceMean H :=
    (reference_mean_pos_reindex (poolMarkPerm (extendPoolMarks S b)) H).symm
  simp only [hm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc]
  have hnon : (Fintype.card (S → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hnon, one_mul]

end
end WindowMerge
