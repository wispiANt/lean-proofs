module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Tactic.FieldSimp
public import Joined.WindowMerge.PoolDrift

@[expose] public section

open scoped BigOperators
namespace WindowMerge
noncomputable section

variable {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
  [Fintype α] [DecidableEq α]

abbrev Positions (K : ℕ) (I O : Type*) := PoolPositions K I O
abbrev PoolNormalizationOrders (K : ℕ) (I O α : Type*) := Positions K I O ≃ α

private theorem ref_mean_one [Nonempty (PoolNormalizationOrders K I O α)] :
    referenceMean (K := K) (I := I) (O := O) (α := α) 1 = 1 := by
  change (∑ _ : PoolNormalizationOrders K I O α, (1 : ℝ) * 1) / (Fintype.card (PoolNormalizationOrders K I O α) : ℝ) = 1
  simp

theorem ref_mean_const [Nonempty (PoolNormalizationOrders K I O α)] (x : ℝ) :
    referenceMean (fun _ : PoolNormalizationOrders K I O α => x) = x := by
  have he : (fun _ : PoolNormalizationOrders K I O α => x) = x • (1 : PoolNormalizationOrders K I O α → ℝ) := by
    funext i
    simp
  rw [he, map_smul, ref_mean_one, smul_eq_mul, mul_one]

/-- The mean of the label at any single position is the population mean. -/
theorem reference_coordinate_mean [Nonempty (PoolPositions K I O ≃ α)] (v : α → ℝ)
    (i : PoolPositions K I O) :
    referenceMean (fun p : (PoolPositions K I O ≃ α) => v (p i)) = (∑ x, v x) / Fintype.card α := by
  let f (j : Positions K I O) (p : PoolNormalizationOrders K I O α) := v (p j)
  have hc (j : Positions K I O) : referenceMean (f j) = referenceMean (f i) := by
    simpa [f] using reference_mean_pos_reindex (Equiv.swap j i) (f j)
  have hsum : (∑ j, f j) = fun _ => ∑ x, v x := by
    funext p
    rw [Finset.sum_apply]
    exact Fintype.sum_equiv p _ _ (fun _ => rfl)
  have hN : Fintype.card (Positions K I O) = Fintype.card α :=
    Fintype.card_congr (Classical.choice inferInstance : PoolNormalizationOrders K I O α)
  have heval : (∑ j, referenceMean (f j)) = ∑ x, v x := by
    rw [← map_sum, hsum, ref_mean_const]
  simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN] at heval
  have hpos : (0 : ℝ) < Fintype.card α := by
    rw [← hN]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  change referenceMean (f i) = _
  apply (eq_div_iff hpos.ne').2
  simpa [mul_comm] using heval

/-- Mixed coordinate moment under a uniformly random ordering, for a centered second score. -/
theorem reference_coordinates_product [Nonempty (PoolPositions K I O ≃ α)]
    (v g : α → ℝ) (hg : ∑ x, g x = 0) (i j : PoolPositions K I O) (hij : i ≠ j) :
    referenceMean (fun p : (PoolPositions K I O ≃ α) => v (p i)*g (p j)) =
      -(∑ x, v x*g x) / ((Fintype.card α : ℝ)*(Fintype.card α-1)) := by
  let f (k : Positions K I O) (p : PoolNormalizationOrders K I O α) := v (p i)*g (p k)
  have heq (k : Positions K I O) (hk : k ≠ i) : referenceMean (f k) = referenceMean (f j) := by
    by_cases he : k = j
    · subst k; rfl
    · simpa [f, Equiv.swap_apply_of_ne_of_ne hk.symm hij] using
        reference_mean_pos_reindex (Equiv.swap k j) (f k)
  have hsum : (∑ k, f k) = 0 := by
    funext p
    simp only [Finset.sum_apply, Pi.zero_apply, f, ← Finset.mul_sum]
    rw [show ∑ k, g (p k) = ∑ x, g x from Fintype.sum_equiv p _ _ fun _ => rfl, hg, mul_zero]
  have hN : Fintype.card (Positions K I O) = Fintype.card α :=
    Fintype.card_congr (Classical.choice inferInstance : PoolNormalizationOrders K I O α)
  have hpos : 1 < Fintype.card α := by
    rw [← hN]
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨i, j, hij⟩⟩
  have hd : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hd1 : (0 : ℝ) < (Fintype.card α : ℝ)-1 := by
    have h : (1 : ℝ) < Fintype.card α := by exact_mod_cast hpos
    linarith
  have heval : (∑ k, referenceMean (f k)) = 0 := by rw [← map_sum, hsum, map_zero]
  rw [← Finset.sum_erase_add Finset.univ (fun k => referenceMean (f k)) (Finset.mem_univ i),
    Finset.sum_congr rfl (fun k hk => heq k (Finset.mem_erase.mp hk).1),
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, hN, Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one] at heval
  have hdiag : referenceMean (f i) = (∑ x, v x*g x) / (Fintype.card α : ℝ) :=
    reference_coordinate_mean (fun x => v x*g x) i
  rw [hdiag] at heval
  change referenceMean (f j) = _
  apply (eq_div_iff (mul_ne_zero hd.ne' hd1.ne')).2
  have h := congrArg (fun x : ℝ => (Fintype.card α : ℝ)*x) heval
  field_simp at h
  linear_combination h

/-- Covariance of two centered linear scores on the same fixed set of positions. -/
theorem reference_subset_covariance [Nonempty (PoolPositions K I O ≃ α)] (v g : α → ℝ)
    (hg : ∑ x, g x = 0) (T : Finset (PoolPositions K I O)) (hN : 1 < (Fintype.card α : ℝ)) :
    referenceMean (fun p : (PoolPositions K I O ≃ α) =>
        (∑ i ∈ T, v (p i))*(∑ j ∈ T, g (p j))) =
      ((T.card : ℝ)*(Fintype.card α-T.card) /
        ((Fintype.card α : ℝ)*(Fintype.card α-1))) * ∑ x, v x*g x := by
  classical
  let N : ℝ := Fintype.card α
  let B := ∑ x, v x*g x
  let f (i j : Positions K I O) (p : PoolNormalizationOrders K I O α) := v (p i)*g (p j)
  by_cases hT : T = ∅
  · simp only [hT, Finset.sum_empty, mul_zero, Finset.card_empty, Nat.cast_zero, zero_mul, zero_div]
    exact ref_mean_const 0
  have hk : 1 ≤ T.card := Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT))
  have hprod : (fun p : PoolNormalizationOrders K I O α =>
        (∑ i ∈ T, v (p i))*(∑ j ∈ T, g (p j))) = ∑ i ∈ T, ∑ j ∈ T, f i j := by
    funext p
    simp only [Finset.sum_apply, f, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hprod]
  simp only [map_sum]
  have hrow (i : Positions K I O) (hi : i ∈ T) :
      (∑ j ∈ T, referenceMean (f i j)) = (T.card-1) * (-B/(N*(N-1))) + B/N := by
    rw [← Finset.sum_erase_add T (fun j => referenceMean (f i j)) hi]
    rw [Finset.sum_congr rfl (fun j hj => reference_coordinates_product v g hg i j
      (Finset.mem_erase.mp hj).1.symm), Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
      Nat.cast_sub hk, Nat.cast_one]
    rw [show referenceMean (f i i) = B/N from reference_coordinate_mean (fun x => v x*g x) i]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  change (T.card : ℝ) * _ = _ / (N*(N-1)) * B
  have hN' : 1 < N := hN
  have h0 : N ≠ 0 := by linarith
  have h1 : N-1 ≠ 0 := by linarith
  field_simp
  dsimp [N]
  ring

/-- Under the manuscript's score normalization the corrected drift coefficient
is the mixed pair coefficient, irrespective of the size of the pool. -/
theorem fixed_size_translation_normalization [Nonempty (PoolPositions K I O ≃ α)]
    (v g : α → ℝ) (hg : ∑ x, g x = 0) (d a r : ℝ)
    (T : Finset (PoolPositions K I O)) (hN : 1 < (Fintype.card α : ℝ))
    (hd : 0 < d) (ha : 0 < a) (har : a < r)
    (hfull : (Fintype.card α : ℝ) = r*d) (hsize : (T.card : ℝ) = a*d) :
    referenceMean (fun p : (PoolPositions K I O ≃ α) =>
        (∑ i ∈ T, v (p i))*(∑ j ∈ T, g (p j))) / (a*(1-a/r)) =
      d*(∑ x, v x*g x)/((Fintype.card α : ℝ)-1) := by
  rw [reference_subset_covariance v g hg T hN, hsize, hfull]
  have hr : 0 < r := ha.trans har
  have h0 : r*d-1 ≠ 0 := by rw [← hfull]; linarith
  have h1 : 1-a/r ≠ 0 := ne_of_gt (sub_pos.mpr ((div_lt_one hr).2 har))
  field_simp

/-- Mean product of score gaps at two distinct positions. -/
theorem reference_gap_product [Nonempty (PoolPositions K I O ≃ α)]
    (v g : α → ℝ) (hg : ∑ x, g x = 0) (i j : PoolPositions K I O)
    (hij : i ≠ j) (hN : 1 < (Fintype.card α : ℝ)) :
    referenceMean (fun p : (PoolPositions K I O ≃ α) => (v (p i)-v (p j))*(g (p i)-g (p j))) =
      2*(∑ x, v x*g x)/((Fintype.card α : ℝ)-1) := by
  let f (a b : Positions K I O) (p : PoolNormalizationOrders K I O α) := v (p a) * g (p b)
  have hsplit : (fun p : PoolNormalizationOrders K I O α => (v (p i)-v (p j))*(g (p i)-g (p j))) =
      f i i - f i j - f j i + f j j := by
    funext p
    simp only [f, Pi.sub_apply, Pi.add_apply]
    ring
  rw [hsplit, map_add, map_sub, map_sub]
  have hmean (a : Positions K I O) :
      referenceMean (f a a) = (∑ x, v x*g x)/Fintype.card α :=
    reference_coordinate_mean (fun x => v x*g x) a
  rw [hmean i, hmean j,
    show referenceMean (f i j) = _ from reference_coordinates_product v g hg i j hij,
    show referenceMean (f j i) = _ from reference_coordinates_product v g hg j i hij.symm]
  have hN0 : (Fintype.card α : ℝ) ≠ 0 := by linarith
  have hN1 : (Fintype.card α : ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

/-- The exact mixed-score mean of the sum of independent forward exchange
increments, conditional on the fixed number of marked pairs. -/
theorem reference_forward_translation_mean [Nonempty (PoolPositions K I O ≃ α)]
    (v g : α → ℝ) (hg : ∑ x, g x = 0) (c : ℝ)
    (S : Finset (Fin K)) (hN : 1 < (Fintype.card α : ℝ)) :
    referenceMean (fun p : (PoolPositions K I O ≃ α) =>
      ∑ j ∈ S, (c * max (poolSlot v j.val p) 0) * poolSlot g j.val p) =
      S.card*c*(∑ x, v x*g x)/((Fintype.card α : ℝ)-1) := by
  let f (j : Fin K) (p : PoolNormalizationOrders K I O α) := max (poolSlot v j.val p) 0 * poolSlot g j.val p
  let q (j : Fin K) (p : PoolNormalizationOrders K I O α) := poolSlot v j.val p * poolSlot g j.val p
  have hpair (j : Fin K) : referenceMean (f j) = (∑ x, v x*g x)/((Fintype.card α : ℝ)-1) := by
    have hsum : f j + (fun p => f j ((pairSwap j).trans p)) = q j := by
      funext p
      simp only [f, q, Pi.add_apply, pairSwap_slot, ite_true]
      have hm (x : ℝ) : max x 0 - max (-x) 0 = x := by
        rcases le_total x 0 with hx | hx
        · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
        · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      linear_combination poolSlot g j.val p * hm (poolSlot v j.val p)
    have hs := congrArg (referenceMean (K := K) (I := I) (O := O) (α := α)) hsum
    rw [map_add, ← reference_mean_pos_reindex (pairSwap j) (f j)] at hs
    have hq : referenceMean (q j) = 2*(∑ x, v x*g x)/((Fintype.card α : ℝ)-1) := by
      simpa [q, poolSlot, j.isLt] using reference_gap_product v g hg
        (Sum.inl (Sum.inl j)) (Sum.inr (Sum.inl j)) Sum.inl_ne_inr hN
    rw [hq] at hs
    linarith [show 2*(∑ x, v x*g x)/((Fintype.card α : ℝ)-1) =
      2*((∑ x, v x*g x)/((Fintype.card α : ℝ)-1)) by ring]
  have hfactor : (fun p : PoolNormalizationOrders K I O α =>
      ∑ j ∈ S, (c * max (poolSlot v j.val p) 0)*poolSlot g j.val p) = c • ∑ j ∈ S, f j := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum, f, mul_assoc]
  rw [hfactor, map_smul, map_sum]
  simp only [hpair, Finset.sum_const, nsmul_eq_mul, smul_eq_mul]
  ring

/-- The conditional fixed-count translation is exactly the corrected
coefficient times the displacement scaled by the marked count. -/
theorem fixed_size_forward_translation [Nonempty (PoolPositions K I O ≃ α)]
    (v g : α → ℝ) (hg : ∑ x, g x = 0) (d a r s l : ℝ)
    (S : Finset (Fin K)) (T : Finset (PoolPositions K I O))
    (hN : 1 < (Fintype.card α : ℝ)) (hd : 0 < d) (ha : 0 < a) (har : a < r)
    (hfull : (Fintype.card α : ℝ) = r*d) (hsize : (T.card : ℝ) = a*d) :
    referenceMean (fun p : PoolPositions K I O ≃ α =>
      ∑ j ∈ S, ((s*d/l) * max (poolSlot v j.val p) 0) * poolSlot g j.val p) =
      (s*S.card/l) *
        (referenceMean (fun p : PoolPositions K I O ≃ α =>
          (∑ i ∈ T, v (p i))*(∑ j ∈ T, g (p j))) / (a*(1-a/r))) := by
  rw [reference_forward_translation_mean v g hg _ S hN,
    fixed_size_translation_normalization v g hg d a r T hN hd ha har hfull hsize]
  ring


/-- The labels at any list of distinct positions are a uniform ordered sample
without replacement. -/
theorem reference_embedding_mean {β : Type*} [Fintype β] [DecidableEq β]
    [Nonempty (PoolPositions K I O ≃ α)]
    (e : β ↪ PoolPositions K I O) (H : (β ↪ α) → ℝ) :
    referenceMean (fun p : PoolPositions K I O ≃ α => H (e.trans p.toEmbedding)) =
      (∑ t : β ↪ α, H t) / Fintype.card (β ↪ α) := by
  let f (t : β ↪ Positions K I O) (p : PoolNormalizationOrders K I O α) := H (t.trans p.toEmbedding)
  have hreindex (t : β ↪ Positions K I O) : referenceMean (f t) = referenceMean (f e) := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair t e t.injective e.injective
    rw [reference_mean_pos_reindex σ (f t)]
    congr 1
    funext p
    apply congrArg H
    ext b
    exact congrArg p (hσ b)
  have hsum : (∑ t, f t) = fun _ => ∑ t : β ↪ α, H t := by
    funext p
    simp only [Finset.sum_apply, f]
    exact Fintype.sum_equiv ((Equiv.refl β).embeddingCongr p) _ _ fun t => by
      apply congrArg H
      ext b
      rfl
  have hcard : Fintype.card (β ↪ Positions K I O) = Fintype.card (β ↪ α) :=
    Fintype.card_congr ((Equiv.refl β).embeddingCongr (Classical.choice inferInstance))
  have hpos : 0 < (Fintype.card (β ↪ α) : ℝ) := by
    rw [← hcard]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have heval : (∑ t, referenceMean (f t)) = ∑ t : β ↪ α, H t := by
    rw [← map_sum, hsum, ref_mean_const]
  simp_rw [hreindex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at heval
  exact (eq_div_iff hpos.ne').2 (by simpa only [mul_comm] using heval)

end
end WindowMerge
