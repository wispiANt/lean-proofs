module

public import Brualdi.Packing
public import Brualdi.Transfer.Active
public import Brualdi.Transfer.Row

@[expose] public section

namespace BipartiteFeedback

open Finset

variable {r c : ℕ}

/-- The cover assigns nonnegative weights to all ordered pairs of vertices.
Only its values on arcs must dominate the completed lengths. -/
private theorem completed_cost_le_cover (P N : Fin c → Finset (Fin r))
    (L : ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)) → ℝ) (hL : ∀ e, 0 ≤ L e)
    (p : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → ℝ)
    (hdom : ∀ u v, Arc P N u v → p u v ≤ L (u,v)) :
    totalLength P N p ≤ ∑ e, L e := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  unfold totalLength
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · simp only [Fintype.sum_sum_type, sum_add_distrib]
    rw [sum_comm (s := univ) (t := univ) (f := fun i x => L (.inl i, .inr x))]
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hL _)
    refine sum_le_sum fun x _ => ?_
    exact (sum_le_sum fun i hi => hdom (.inl i) (.inr x) hi).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hL _)
  · refine sum_le_sum fun x _ => ?_
    rw [Fintype.sum_sum_type]
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => hL _)
    exact (sum_le_sum fun i hi => hdom (.inr x) (.inl i) hi).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hL _)

/-- One fractional packing certifies both bounds on the same block. D may be
empty, in which case the column term is zero under Lean's division convention. -/
theorem block_fractional (hc : 0 < c) (P N : Fin c → Finset (Fin r))
    (D : Finset (Fin r)) (hd : ∀ x, P x ⊆ D ∧ N x ⊆ D) :
    ∃ w : ↥(cycleFamily P N) → ℝ, (∀ Z, 0 ≤ w Z) ∧
      (∀ e, (∑ Z, if e ∈ Z.val then w Z else 0) ≤ 1) ∧
      max ((∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2)) / (2 * (D.card : ℝ)))
        ((∑ i, ((rowCount P i)^2 + (rowCount N i)^2)) / (2 * (c : ℝ))) -
        imbalance P N ≤ ∑ Z, w Z := by
  classical
  let inc (Z : ↥(cycleFamily P N)) (e : (Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)) : ℝ :=
    if e ∈ Z.val then 1 else 0
  let W := max ((∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2)) / (2 * (D.card : ℝ)))
    ((∑ i, ((rowCount P i)^2 + (rowCount N i)^2)) / (2 * (c : ℝ))) - imbalance P N
  suffices h : ∃ w : ↥(cycleFamily P N) → ℝ, (∀ Z, 0 ≤ w Z) ∧
      (∑ Z, w Z) = max 0 W ∧ ∀ e, (∑ Z, w Z * inc Z e) ≤ 1 by
    obtain ⟨w, hw, hwW, hcap⟩ := h
    exact ⟨w, hw, by simpa [inc, mul_ite] using hcap, (le_max_right 0 W).trans_eq hwW.symm⟩
  apply packing_of_cover_bound inc (fun _ => 1) _ (le_max_left _ _) (fun _ => zero_le_one)
  intro L hL hcover
  simp only [one_mul]
  refine max_le (sum_nonneg fun _ _ => hL _) ?_
  have hloop (u) : ¬ Arc P N u u := by cases u <;> simp [Arc]
  have hcycle (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)) (hn : 2 ≤ n)
      (hclose : v n = v 0) (hinj : Set.InjOn v (Set.Iio n))
      (harc : ∀ k < n, Arc P N (v k) (v (k + 1))) :
      1 ≤ ∑ k ∈ range n, L (v k, v (k + 1)) := by
    let f (k : ℕ) := (v k, v (k + 1))
    have hm : (range n).image f ∈ cycleFamily P N :=
      mem_filter.mpr ⟨mem_univ _, n, v, hn, hclose, hinj, harc, rfl⟩
    have h := hcover ⟨_, hm⟩
    simp only [inc, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
      univ_inter] at h
    rw [sum_image] at h
    · exact h
    · intro i hi j hj he
      exact hinj (mem_range.mp hi) (mem_range.mp hj) (congrArg Prod.fst he)
  obtain ⟨p, hp, hs, ht, hdom⟩ :=
    complete_lengths (L := fun u v => L (u,v)) hloop (fun _ _ _ => hL _) hcycle
  apply le_trans _ (completed_cost_le_cover P N L hL p hdom)
  unfold W
  rw [sub_le_iff_le_add]
  have row : (∑ i, ((rowCount P i)^2 + (rowCount N i)^2)) / (2 * (c : ℝ)) ≤
      totalLength P N p + imbalance P N := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c), mul_comm]
    exact row_slack P N p hp hs ht
  refine max_le ?_ row
  rcases D.card.eq_zero_or_pos with hD | hD
  · rw [hD, Nat.cast_zero, mul_zero, div_zero]
    exact le_trans (by positivity) row
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * D.card), mul_comm]
    exact active_slack P N D hd p hp hs ht

end BipartiteFeedback
