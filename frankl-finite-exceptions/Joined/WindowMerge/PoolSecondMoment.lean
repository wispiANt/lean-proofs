module

public import Joined.WindowMerge.PoolDrift

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]

private abbrev Orders (K : ℕ) (I O α : Type*) := PoolPositions K I O ≃ α

private theorem orientation_square_average (v : α → ℝ) (c : ℝ)
    (s : Finset ℕ) (hs : s ⊆ Finset.range K) (w : Orders K I O α → ℝ)
    (hw : ∀ (j : Fin K), j.val ∈ s → ∀ p, w ((pairSwap j).trans p) = w p) :
    referenceMean (fun p => w p * ∏ j ∈ s, (1 + c * poolSlot v j p)^2) =
      referenceMean (fun p => w p * ∏ j ∈ s, (1 + (c * poolSlot v j p)^2)) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert j s hj ih =>
    have hjK := Finset.mem_range.mp (hs (Finset.mem_insert_self j s))
    let jf : Fin K := ⟨j, hjK⟩
    let f (p : Orders K I O α) := w p * ((1 + c * poolSlot v j p)^2 *
      (∏ i ∈ s, (1 + c * poolSlot v i p)^2))
    let w' (p : Orders K I O α) := w p * (1 + (c * poolSlot v j p)^2)
    let g (p : Orders K I O α) := w' p * ∏ i ∈ s, (1 + c * poolSlot v i p)^2
    have hf : f + (fun p => f ((pairSwap jf).trans p)) = (2 : ℝ) • g := by
      funext p
      have hrest : (∏ i ∈ s, (1 + c * poolSlot v i ((pairSwap jf).trans p))^2) =
          ∏ i ∈ s, (1 + c * poolSlot v i p)^2 := by
        apply Finset.prod_congr rfl
        intro i hi
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [pairSwap_slot, jf, hij, ite_false]
      have hflip : poolSlot v j ((pairSwap jf).trans p) = -poolSlot v j p := by
        simp [pairSwap_slot, jf]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f, g, w', hrest, hflip,
        hw jf (Finset.mem_insert_self j s) p]
      ring
    have hmean := congrArg (referenceMean (K := K) (I := I) (O := O) (α := α)) hf
    rw [map_add, ← reference_mean_pos_reindex (pairSwap jf) f, map_smul, smul_eq_mul] at hmean
    have hg : referenceMean f = referenceMean g := by linarith
    have hw' (i : Fin K) (hi : i.val ∈ s) (p : Orders K I O α) :
        w' ((pairSwap i).trans p) = w' p := by
      have hji : j ≠ i.val := fun h => hj (h.symm ▸ hi)
      simp only [w', hw i (Finset.mem_insert_of_mem hi) p, pairSwap_slot, hji, ite_false]
    simp only [Finset.prod_insert hj]
    change referenceMean f = referenceMean _
    rw [hg]
    change referenceMean (fun p => w' p * ∏ i ∈ s, (1 + c * poolSlot v i p)^2) = _
    rw [ih (fun _ hi => hs (Finset.mem_insert_of_mem hi)) w' hw']
    congr 1
    funext p
    exact mul_assoc _ _ _

/-- Squaring the pool density and averaging over pair orientations replaces every
linear factor by one plus the square of the normalized gap, as in §12.2(a). -/
theorem pool_density_square_mean (v : α → ℝ) (c : ℝ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range K) :
    poolExpect (K := K) (I := I) (O := O) (fun _ : Finset α => 1)
      (fun p => (∏ j ∈ s, (1 + c * poolSlot v j p))^2) =
      poolExpect (K := K) (I := I) (O := O) (fun _ : Finset α => 1)
        (fun p => ∏ j ∈ s, (1 + (c * poolSlot v j p)^2)) := by
  simpa only [one_mul, Finset.prod_pow, referenceMean] using
    (orientation_square_average v c s hs (fun _ : Orders K I O α => 1) (by intros; rfl))

omit [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α] in
/-- Exponential bound on the conditional square-density product in §12.2(a). -/
theorem pool_square_product_exp (v : α → ℝ) (c : ℝ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range K) (p : PoolPositions K I O ≃ α) :
    (∏ j ∈ s, (1 + (c * poolSlot v j p)^2)) ≤
      Real.exp (2*c^2 * (∑ i ∈ slotSet K s,
        ((v (p (Sum.inl (Sum.inl i))))^2 + (v (p (Sum.inr (Sum.inl i))))^2))) := by
  calc
    _ ≤ ∏ j ∈ s, Real.exp ((c * poolSlot v j p)^2) := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        linarith [Real.add_one_le_exp ((c * poolSlot v i p)^2)]
    _ = Real.exp (∑ j ∈ s, (c * poolSlot v j p)^2) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nth_rw 1 [← slotSet_map hs]
      rw [Finset.sum_map, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simp only [Function.Embedding.coeFn_mk, poolSlot, i.isLt, dite_eq_left]
      have hgap (a b : ℝ) : (a-b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a+b)]
      calc
        _ = c^2 * (v (p (Sum.inl (Sum.inl i))) - v (p (Sum.inr (Sum.inl i))))^2 := by ring
        _ ≤ c^2 * (2 * (v (p (Sum.inl (Sum.inl i)))^2 + v (p (Sum.inr (Sum.inl i)))^2)) :=
          mul_le_mul_of_nonneg_left (hgap _ _) (sq_nonneg _)
        _ = _ := by ring

end

end WindowMerge
