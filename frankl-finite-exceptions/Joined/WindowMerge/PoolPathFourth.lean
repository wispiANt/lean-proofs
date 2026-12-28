module

public import Joined.WindowMerge.PoolPathAverage

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

set_option maxHeartbeats 1200000 in
/-- The fourth-moment supremum is bounded by the eighth moment at the
natural squared fluctuation scale. This form works on the same grid
without changing the pool or coupling. -/
theorem pool_grid_error_fourth_from_eighth {M n : ℕ}
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (τ rate l : ℝ) (hτ : 0 < τ) (hrate : 0 ≤ rate) (hl : 0 ≤ l)
    (t : Fin (n+1) → ℝ) (ht : Monotone t) (ht0 : ∀ j, 0 ≤ t j)
    (hscore : ∀ i, |v i| ≤ τ) (hclip : 2*rate*τ*t (Fin.last n) ≤ 1)
    (C : ℝ) (hC : poolGridErrorMoment (K := K) (I := I) (O := O) v rate l t 8 ≤ C*τ^4) :
    poolGridErrorMoment (K := K) (I := I) (O := O) v rate l t 4 ≤ ((C+1)/2)*τ^2 := by
  let Z := Fin (⌊l+l⌋₊+1) × GridPoolOrders (K := K) (I := I) (O := O) M
  let S (z : Z) := slotSet K (Finset.range z.1.val)
  let δ (z : Z) (i : S z) := max (poolSlot v i.val.val z.2) 0
  let W (z : Z) (x : S z → Fin (n+2)) :=
    ∏ i, gridMarkMass t (rate*δ z i) (x i)
  let U (z : Z) (x : S z → Fin (n+2)) :=
    (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty
      (fun j => |(∑ i ∈ referencePool z.2, v i)-
        (∑ i ∈ gridForwardPool v (S z) z.2 j x, v i)-t j|)
  let F (q : ℕ) (z : Z) := ∑ x, W z x*(U z x)^q
  have hW (z : Z) (x : S z → Fin (n+2)) : 0 ≤ W z x := by
    apply Finset.prod_nonneg
    intro i _
    have hδ0 : 0 ≤ δ z i := le_max_right _ _
    have hδ : δ z i ≤ 2*τ := by
      apply max_le _ (by positivity)
      let p := z.2
      let x := p (Sum.inl (Sum.inl i.val))
      let y := p (Sum.inr (Sum.inl i.val))
      rw [poolSlot,dite_eq_left i.val.isLt]
      change v x-v y ≤ 2*τ
      linarith only [le_abs_self (v x),neg_le_abs (v y),hscore x,hscore y]
    refine grid_mark_mass_nonneg t (rate*δ z i) (mul_nonneg hrate hδ0) ht ht0 ?_ (x i)
    intro j
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hδ hrate) (ht (Fin.le_last j))
      (ht0 j) (by positivity)
    exact h.trans (by linarith only [hclip])
  have hmass (z : Z) : (∑ x, W z x) = 1 := by
    unfold W
    rw [← Fintype.prod_sum]
    simp only [grid_mark_mass_total,Finset.prod_const_one]
  have hlocal (z : Z) : F 4 z ≤ (F 8 z+τ^4)/(2*τ^2) := by
    let r := 2*τ^2
    have hr : 0 < r := by dsimp [r]; positivity
    apply (le_div_iff₀ hr).2
    simp only [F,Finset.sum_mul]
    calc
      _ ≤ ∑ x, W z x*((U z x)^8+τ^4) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h : (U z x)^4*r ≤ (U z x)^8+τ^4 := by
          dsimp only [r]
          nlinarith only [sq_nonneg ((U z x)^4-τ^2)]
        calc
          _ = W z x*((U z x)^4*r) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h (hW z x)
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib,← Finset.sum_mul,hmass,one_mul]
  change resetReferenceMean l (F 4) ≤ _
  refine (reset_reference_mono l hl _ (fun z : Z => (F 8 z+τ^4)/(2*τ^2)) hlocal).trans ?_
  have he : (fun z : Z => (F 8 z+τ^4)/(2*τ^2)) =
      (2*τ^2)⁻¹ • (F 8+(fun _ : Z => τ^4)) := by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, div_eq_mul_inv, mul_comm]
  rw [he,map_smul,smul_eq_mul,map_add,reset_reference_const]
  have h : resetReferenceMean l (F 8) ≤ C*τ^4 := hC
  have ht : 0 ≤ (2*τ^2)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add h (le_refl (τ^4))) ht).trans_eq ?_
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  field_simp

/-- Monotonicity of the cumulative score drop controls the error between
mesh points, even when a jump occurs between the observations. -/
theorem path_translation_between (J : ℝ → ℝ) (lo s hi : ℝ) (hlo : lo ≤ s) (hhi : s ≤ hi)
    (hJlo : J lo ≤ J s) (hJhi : J s ≤ J hi) :
    |J s-s| ≤ max |J lo-lo| |J hi-hi|+(hi-lo) := by
  rw [abs_le]
  constructor
  · linarith only [hlo,hhi,hJlo,neg_le_abs (J lo-lo),le_max_left |J lo-lo| |J hi-hi|]
  · linarith only [hlo,hhi,hJhi,le_abs_self (J hi-hi),le_max_right |J lo-lo| |J hi-hi|]

end
end WindowMerge
