module

public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.CenterPairVariance
public import Joined.WindowMerge.OrientationVariance

@[expose] public section

open scoped BigOperators
namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    [Fintype α] [DecidableEq α] [Nonempty (PoolPositions K I O ≃ α)]

omit [Nonempty (PoolPositions K I O ≃ α)] in
private theorem mean_mono (a b : (PoolPositions K I O ≃ α) → ℝ)
    (h : ∀ p, a p ≤ b p) : referenceMean a ≤ referenceMean b := by
  change (∑ p, (1 : ℝ)*a p)/(Fintype.card (PoolPositions K I O ≃ α) : ℝ) ≤
    (∑ p, (1 : ℝ)*b p)/(Fintype.card (PoolPositions K I O ≃ α) : ℝ)
  simp only [one_mul]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (Nat.cast_nonneg _)

omit [DecidableEq α] in
private theorem gap_product_sum (v g : α → ℝ) (hg : ∑ i, g i = 0) :
    (∑ i, ∑ j, (v i-v j)*(g i-g j)) = 2*(Fintype.card α : ℝ)*∑ i, v i*g i := by
  let N : ℝ := Fintype.card α
  let B := ∑ j, v j*g j
  have hrow (i : α) :
      (∑ j, (v i-v j)*(g i-g j)) = N*(v i*g i)+B-(∑ j, v j)*g i := by
    simp_rw [show ∀ a b c d : ℝ, (a-b)*(c-d) = a*c + b*d - a*d - b*c by
      intros; ring, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hg, N, B]
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hg, mul_zero, sub_zero,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  change N*B+N*B = 2*N*B
  ring

/-- At a fixed marked count the fluctuations of the conditional forward
mean have the square-gap scale in §12.4(a). The formula uses the doubled
positive-gap sum before multiplication by the edge rate. -/
theorem reference_forward_mean_fluctuation (S : Finset (Fin K))
    (v g : α → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (hv : ∀ x, |v x| ≤ τ)
    (hg : ∑ i, g i = 0) (hN : 4 ≤ Fintype.card α) :
    let N := (Fintype.card α : ℝ)
    let μ := 2*(∑ i, v i*g i)/(N-1)
    referenceMean (fun p : PoolPositions K I O ≃ α =>
      (2*(∑ j ∈ S, max (poolSlot v j.val p) 0 * poolSlot g j.val p)-S.card*μ)^2) ≤
        24*S.card*τ^2*((∑ i, (g i)^2)/(N-1)) := by
  intro N μ
  let Q := (∑ i, (g i)^2)/(N-1)
  change _ ≤ 24*S.card*τ^2*Q
  have hn : 4 ≤ N := by dsimp [N]; exact_mod_cast hN
  have hn1 : 1 < N := by linarith
  have hden : 0 < N*(N-1) := mul_pos (by linarith) (by linarith)
  have hgap (i j : α) : (v i-v j)^2 ≤ 4*τ^2 := by
    have hh := (abs_sub (v i) (v j)).trans (add_le_add (hv i) (hv j))
    have hc : (v i-v j)^2 ≤ (τ+τ)^2 := (sq_le_sq).2 (by simpa only [abs_of_nonneg (add_nonneg hτ hτ)] using hh)
    nlinarith only [hc]
  let f (i j : α) := (v i-v j)*(g i-g j)
  have fmean : (∑ i, ∑ j, f i j)/(N*(N-1)) = μ := by
    unfold f μ
    rw [gap_product_sum v g hg]
    change 2*N*_/(N*(N-1)) = _
    have h0 : N ≠ 0 := by linarith
    have h1 : N-1 ≠ 0 := by linarith
    field_simp [h0, h1]
  have hsquares : (∑ i, ∑ j, (g i-g j)^2) = 2*N*∑ i, (g i)^2 := by
    have h := gap_product_sum g g hg
    simpa only [N, pow_two] using h
  have hbound : ((∑ i, ∑ j, (f i j)^2)/(N*(N-1))) ≤ 8*τ^2*Q := by
    have hsum : (∑ i, ∑ j, (f i j)^2) ≤ 4*τ^2*(∑ i, ∑ j, (g i-g j)^2) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [show (f i j)^2 = (v i-v j)^2*(g i-g j)^2 by unfold f; ring]
        exact mul_le_mul_of_nonneg_right (hgap i j) (sq_nonneg _)
    refine (div_le_div_of_nonneg_right hsum hden.le).trans_eq ?_
    rw [hsquares]
    dsimp only [Q]
    have h0 : N ≠ 0 := by linarith
    have h1 : N-1 ≠ 0 := by linarith
    field_simp [h0, h1]
    ring
  have heven : referenceMean (fun p : PoolPositions K I O ≃ α =>
      ((∑ j ∈ S, poolSlot v j.val p * poolSlot g j.val p)-S.card*μ)^2) ≤
      16*S.card*τ^2*Q := by
    have H := reference_raw_pair_sum_variance (I := I) (O := O) S f
      (fun i j => by unfold f; ring) (fun i => by simp [f]) hN
    dsimp only at H
    change referenceMean (fun p : PoolPositions K I O ≃ α =>
      ((∑ i ∈ S, f (p (Sum.inl (Sum.inl i))) (p (Sum.inr (Sum.inl i)))) -
        S.card*((∑ i, ∑ j, f i j)/(N*(N-1))))^2) ≤ _ at H
    rw [fmean] at H
    calc
      _ ≤ 2*S.card*((∑ i, ∑ j, (f i j)^2)/(N*(N-1))) := by
        simpa only [f, poolSlot, Fin.isLt, dite_true] using H
      _ ≤ (2*S.card)*(8*τ^2*Q) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring
  have hodd (j : Fin K) :
      referenceMean (fun p : PoolPositions K I O ≃ α =>
        (poolSlot v j.val p)^2*(poolSlot g j.val p)^2) ≤ 8*τ^2*Q := by
    have he : referenceMean (fun p : PoolPositions K I O ≃ α =>
        (poolSlot g j.val p)^2) = 2*Q := by
      rw [show 2*Q = 2*(∑ i, g i*g i)/(N-1) by dsimp [Q]; simp only [pow_two]; ring]
      simpa only [poolSlot, j.isLt, dite_true, pow_two, N] using
        reference_gap_product (I := I) (O := O) g g hg (Sum.inl (Sum.inl j)) (Sum.inr (Sum.inl j))
          Sum.inl_ne_inr hn1
    calc
      _ ≤ referenceMean (fun p => (4*τ^2)*(poolSlot g j.val p)^2) :=
        mean_mono _ _ fun p => mul_le_mul_of_nonneg_right
          (by simpa only [poolSlot, j.isLt, dite_true] using
            hgap (p (Sum.inl (Sum.inl j))) (p (Sum.inr (Sum.inl j)))) (sq_nonneg _)
      _ = 8*τ^2*Q := by
        change referenceMean ((4*τ^2) • (fun p => (poolSlot g j.val p)^2)) = _
        rw [map_smul, he, smul_eq_mul]
        ring
  rw [reference_forward_orientation_square]
  have hh : (∑ j ∈ S, referenceMean (fun p : PoolPositions K I O ≃ α =>
      (poolSlot v j.val p)^2*(poolSlot g j.val p)^2)) ≤ S.card*(8*τ^2*Q) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun j (_ : j ∈ S) => hodd j)
  have h := add_le_add heven hh
  convert h using 1
  ring

end
end WindowMerge
