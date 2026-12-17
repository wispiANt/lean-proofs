module

public import Mathlib

@[expose] public section

/-! Monomer probabilities for any finite graph, using only the matching recurrence. -/
namespace Deletion
open scoped Classical

variable {V : Type*} {t : ℝ} {Z : Set V → ℝ} {N : V → Finset V}

noncomputable def p (t : ℝ) (Z : Set V → ℝ) (i : V) (A : Set V) : ℝ :=
  if i ∈ A then t * Z (A \ {i}) / Z A else 0

private noncomputable def w (Z : Set V → ℝ) (A : Set V) (k : V) : ℝ :=
  if k ∈ A then Z (A \ {k}) else 0

variable (ht : 0 < t) (hz : ∀ A, 0 < Z A) (hn : ∀ i, i ∉ N i)
    (hr : ∀ A i, i ∈ A → Z A = t * Z (A \ {i}) +
      ∑ k ∈ N i, if k ∈ A then Z ((A \ {i}) \ {k}) else 0)

include hn hr in
private theorem rec_eq (A : Set V) (i : V) (hi : i ∈ A) :
    Z A = t * Z (A \ {i}) + ∑ k ∈ N i, w Z (A \ {i}) k := by
  refine (hr A i hi).trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_))
  intro k hk
  have hki : k ≠ i := fun h => hn i (h ▸ hk)
  simp [w, hki]

private theorem commute (A : Set V) (j k : V) :
    (A \ {j}) \ {k} = (A \ {k}) \ {j} := by
  ext
  simp only [Set.mem_sdiff]
  tauto

include hz in
private theorem exchange (B : Set V) (j k : V) (hj : j ∈ B) :
    w Z B k * p t Z j (B \ {k}) = t * w Z (B \ {j}) k := by
  by_cases h : k = j
  · subst k
    simp [w, p]
  by_cases hk : k ∈ B
  · simp [w, p, hk, hj, h, Ne.symm h, commute B k j]
    field_simp [(hz (B \ {k})).ne']
  · simp [w, hk]

/- Condition on the block of i and subtract the law after deletion. -/
include hz hn hr in
private theorem difference (A : Set V) (i : V) (hi : i ∈ A) (j : V) :
    Z A * (p t Z j A - p t Z j (A \ {i})) =
      (if j = i then t * Z (A \ {i}) else 0) +
      ∑ k ∈ N i, w Z (A \ {i}) k *
        (p t Z j ((A \ {i}) \ {k}) - p t Z j (A \ {i})) := by
  by_cases h : j = i
  · subst j
    simp [p, hi]
    field_simp [(hz A).ne']
  by_cases hj : j ∈ A
  · have hj' : j ∈ A \ {i} := ⟨hj, h⟩
    have hi' : i ∈ A \ {j} := ⟨hi, Ne.symm h⟩
    have h₁ : Z A * p t Z j A = t * Z (A \ {j}) := by
      rw [p, ite_eq_left hj]
      field_simp [(hz A).ne']
    have h₂ : Z (A \ {i}) * p t Z j (A \ {i}) = t * Z ((A \ {i}) \ {j}) := by
      rw [p, ite_eq_left hj']
      field_simp [(hz (A \ {i})).ne']
    rw [mul_sub, h₁, rec_eq hn hr _ _ hi', commute A j i, rec_eq hn hr A i hi,
      ite_eq_right h, zero_add, add_mul, mul_assoc, h₂, mul_add, Finset.mul_sum, Finset.sum_mul]
    simp only [mul_sub, exchange hz _ j _ hj', Finset.sum_sub_distrib]
    ring
  · simp [p, h, hj]

variable [Fintype V]

include ht hz hn hr in
theorem deletion (A : Set V) (i : V) (hi : i ∈ A) :
    (∑ j, |p t Z j A - p t Z j (A \ {i})|) ≤ 1 := by
  have hw (k : V) : 0 ≤ w Z (A \ {i}) k := by
    unfold w
    split
    · exact (hz _).le
    · exact le_rfl
  have step (k : V) :
      (∑ j, |p t Z j ((A \ {i}) \ {k}) - p t Z j (A \ {i})|) ≤ 1 := by
    by_cases hk : k ∈ A \ {i}
    · simp_rw [abs_sub_comm (p t Z _ ((A \ {i}) \ {k}))]
      exact deletion (A \ {i}) k hk
    · simp [Set.sdiff_singleton_eq_self hk]
  apply (mul_le_mul_iff_right₀ (hz A)).mp
  rw [mul_one, Finset.mul_sum]
  calc
    _ ≤ ∑ j, ((if j = i then t * Z (A \ {i}) else 0) +
        ∑ k ∈ N i, w Z (A \ {i}) k *
          |p t Z j ((A \ {i}) \ {k}) - p t Z j (A \ {i})|) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← abs_of_pos (hz A), ← abs_mul, difference hz hn hr A i hi j]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · split
        · exact (abs_of_pos (mul_pos ht (hz _))).le
        · simp
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun k _ => by rw [abs_mul, abs_of_nonneg (hw k)]
    _ ≤ t * Z (A \ {i}) + ∑ k ∈ N i, w Z (A \ {i}) k := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
        Finset.sum_comm]
      refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (hw k) (step k)
    _ = _ := (rec_eq hn hr A i hi).symm
termination_by A.ncard
decreasing_by
  exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun he => (he hi).2 rfl⟩

include ht hz hn hr in
theorem reciprocal (A : Set V) (i : V) (hi : i ∈ A) :
    t^2 / p t Z i A ≤ t^2 + 1 + ∑ j ∈ N i, p t Z j A := by
  calc
    _ = t * Z A / Z (A \ {i}) := by
      rw [p, ite_eq_left hi]
      field_simp [ht.ne', (hz A).ne', (hz (A \ {i})).ne']
    _ = t^2 + ∑ j ∈ N i, p t Z j (A \ {i}) := by
      rw [rec_eq hn hr A i hi, mul_add, add_div, Finset.mul_sum, Finset.sum_div]
      congr 1
      · field_simp [(hz (A \ {i})).ne']
      · refine Finset.sum_congr rfl fun j _ => ?_
        unfold w p
        split <;> simp
    _ ≤ _ := by
      have hd : (∑ j ∈ N i, p t Z j (A \ {i})) - (∑ j ∈ N i, p t Z j A) ≤ 1 := by
        rw [← Finset.sum_sub_distrib]
        refine le_trans ?_ (deletion ht hz hn hr A i hi)
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ (N i)) (by intros; exact abs_nonneg _))
        exact Finset.sum_le_sum fun j _ => by rw [abs_sub_comm]; exact le_abs_self _
      linarith
end Deletion
