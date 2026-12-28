module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Joined.WindowMerge.ForwardEnergy
public import Joined.WindowMerge.PoolSampling

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace WindowMerge

noncomputable section

/-- The label positions read by the pool after the indicated slot exchanges. -/
def exchangedPosition {K : ℕ} {I O : Type*} (b : Fin K → Bool) :
    (Fin K ⊕ I) → PoolPositions K I O
  | Sum.inl j => if b j = true then Sum.inr (Sum.inl j) else Sum.inl (Sum.inl j)
  | Sum.inr i => Sum.inl (Sum.inr i)

private theorem exchangedPosition_injective {K : ℕ} {I O : Type*} (b : Fin K → Bool) :
    Function.Injective (exchangedPosition (I := I) (O := O) b) := by
  let f : PoolPositions K I O → Option (Fin K ⊕ I)
    | Sum.inl u => some u
    | Sum.inr (Sum.inl j) => some (Sum.inl j)
    | Sum.inr (Sum.inr _) => none
  have h (i : Fin K ⊕ I) : f (exchangedPosition b i) = some i := by
    cases i with
    | inl j => by_cases hj : b j = true <;> simp [exchangedPosition, f, hj]
    | inr j => rfl
  intro i j hij
  exact Option.some_injective _ (by rw [← h i, ← h j, hij])

/-- Exchange one label at each marked slot in the given reference ordering. -/
def exchangedPool {K : ℕ} {I O α : Type*} [Fintype I] [DecidableEq α]
    (b : Fin K → Bool) (p : PoolPositions K I O ≃ α) : Finset α :=
  Finset.univ.image (fun i : Fin K ⊕ I => p (exchangedPosition b i))

/-- The change of a linear statistic of the pool is precisely the sum of the
gaps of the exchanged pairs. -/
theorem exchanged_pool_score_difference {K : ℕ} {I O α : Type*} [Fintype I] [DecidableEq α]
    (b : Fin K → Bool) (p : PoolPositions K I O ≃ α) (g : α → ℝ) :
    (∑ x ∈ referencePool p, g x) - (∑ x ∈ exchangedPool b p, g x) =
      ∑ j, if b j = true then poolSlot g j.val p else 0 := by
  unfold referencePool exchangedPool
  rw [Finset.sum_image (fun _ _ _ _ he => Sum.inl_injective (p.injective he)),
    Finset.sum_image (fun _ _ _ _ he => exchangedPosition_injective b (p.injective he)),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [exchangedPosition, add_sub_add_right_eq_sub]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : b j = true <;> simp [poolSlot, j.isLt, hj]

/-- The pool stays on the same slice after any set of exchanges. -/
theorem exchanged_pool_card {K : ℕ} {I O α : Type*} [Fintype I] [DecidableEq α]
    (b : Fin K → Bool) (p : PoolPositions K I O ≃ α) :
    (exchangedPool b p).card = K + Fintype.card I := by
  have h : Function.Injective (fun i : Fin K ⊕ I => p (exchangedPosition b i)) :=
    p.injective.comp (exchangedPosition_injective b)
  rw [exchangedPool, Finset.card_image_of_injective _ h, Finset.card_univ]
  simp

/-- Only slots in the chosen marked set can exchange. -/
def extendPoolMarks {K : ℕ} (S : Finset (Fin K)) (b : S → Bool) (j : Fin K) : Bool :=
  if h : j ∈ S then b ⟨j,h⟩ else false

/-- Restricting the marks to the chosen slots makes the pool score change
the conditional Bernoulli increment used in the fluctuation estimate. -/
theorem restricted_exchange_score_difference {K : ℕ} {I O α : Type*}
    [Fintype I] [DecidableEq α]
    (S : Finset (Fin K)) (b : S → Bool) (p : PoolPositions K I O ≃ α) (g : α → ℝ) :
    (∑ x ∈ referencePool p, g x) - (∑ x ∈ exchangedPool (extendPoolMarks S b) p, g x) =
      ∑ j : S, if b j = true then poolSlot g j.val.val p else 0 := by
  rw [exchanged_pool_score_difference]
  let f (j : Fin K) := if extendPoolMarks S b j = true then poolSlot g j.val p else 0
  change (∑ j, f j) = _
  calc
    _ = ∑ j ∈ S, f j := (Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by
      simp [f, extendPoolMarks, hj])).symm
    _ = ∑ j : S, f j.val := (Finset.sum_coe_sort S f).symm
    _ = _ := Finset.sum_congr rfl fun j _ => by simp [f, extendPoolMarks, j.property]

/-- The forward energy is the actual mean square of the difference of the
linear statistic between the reference pool and the exchanged pool. -/
theorem forward_pool_energy_is_score_error {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    (S : Finset (Fin K)) (v g : α → ℝ) (c m : ℝ) :
    let P (p : PoolPositions K I O ≃ α) (j : S) :=
      Set.projIcc 0 1 zero_le_one (c*max (poolSlot v j.val.val p) 0)
    forwardPoolEnergy (I := I) (O := O) S v g c m =
      referenceMean (fun p : PoolPositions K I O ≃ α =>
        ∫ b : S → Bool, ((∑ x ∈ referencePool p, g x) -
          (∑ x ∈ exchangedPool (extendPoolMarks S b) p, g x) - m)^2
          ∂(Measure.pi (fun j => bernoulliMeasure true false (P p j)))) := by
  simp only [forwardPoolEnergy, restricted_exchange_score_difference]

end
end WindowMerge
