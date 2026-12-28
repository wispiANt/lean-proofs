module

public import Joined.WindowMerge.PoolLinearMoment
public import Joined.WindowMerge.PoolLinearOrientation
public import Joined.WindowMerge.ReferenceSquaredGap

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

private abbrev Orders (M : ℕ) := PoolPositions K I O ≃ Fin M

private theorem reference_exp_cauchy {M : ℕ} (f g : Orders (K := K) (I := I) (O := O) M → ℝ) :
    (referenceMean fun p => f p*g p)^2 ≤
      (referenceMean fun p => (f p)^2)*(referenceMean fun p => (g p)^2) := by
  change ((∑ p, (1 : ℝ)*(f p*g p)) / (Fintype.card _ : ℝ))^2 ≤
    ((∑ p, (1 : ℝ)*(f p)^2) / (Fintype.card _ : ℝ)) *
      ((∑ p, (1 : ℝ)*(g p)^2) / (Fintype.card _ : ℝ))
  simp only [one_mul, div_pow, div_mul_div_comm, ← pow_two (Fintype.card _ : ℝ)]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

set_option maxHeartbeats 450000 in
/-- The fixed-count tilted score is sub-Gaussian in a finite Taylor
window, after subtracting its exact drift. -/
theorem fixed_count_tilted_linear_exp {M : ℕ} (hM : 0 < M)
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ c θ : ℝ) (hd : 0 < d) (hτ : 0 ≤ τ)
    (ha : ((K+Fintype.card I : ℕ) : ℝ) = a*d)
    (hscore : ∀ i, |v i| ≤ τ) (hcenter : ∑ i, v i = 0)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1)
    (m n₀ : ℕ) (hm : m ≤ K) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hcap : 2*m+n₀ ≤ M) (hc : |c| * τ ≤ 1/16) (hθ : |θ| * τ ≤ 1/16) :
    poolExpect (K := K) (I := I) (O := O)
      (fun U => Real.exp (θ*((∑ i ∈ U, v i)-c*m/d)))
      (fun p => ∏ j ∈ Finset.range m, (1+c*poolSlot v j p)) ≤ Real.exp (35*a*θ^2) := by
  let P := Orders (K := K) (I := I) (O := O) M
  let S := slotSet K (Finset.range m)
  let Q (p : P) := orderedPairEnergy S v p
  let W (p : P) := orderedPoolMidpoint S v p
  let b := θ*c/2+θ^2/4
  let C := θ*c*m/d
  let A (p : P) := Real.exp (θ*W p)
  let B (p : P) := Real.exp (b*Q p-C)
  have hS : Finset.range m ⊆ Finset.range K := Finset.range_subset_range.mpr hm
  have hQ (p : P) : Q p = ∑ j ∈ Finset.range m, (poolSlot v j p)^2 := by
    rw [← slotSet_map hS, Finset.sum_map]
    dsimp only [Q, orderedPairEnergy]
    apply Finset.sum_congr rfl
    intro j _
    simp [leftPosition, rightPosition, poolSlot, j.isLt]
  have hslot (p : P) :
      (∏ j ∈ Finset.range m, (1+c*poolSlot v j p)) =
        ∏ j ∈ S, (1+c*(v (p (leftPosition j))-v (p (rightPosition j)))) := by
    rw [← slotSet_map hS, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro j _
    simp [leftPosition, rightPosition, poolSlot, j.isLt]
  have hgap (x y : Fin M) : |v x-v y| ≤ 2*τ := by
    have h := abs_add_le (v x) (-v y)
    rw [← sub_eq_add_neg, abs_neg] at h
    linarith only [h, hscore x,hscore y]
  have hcc (x y : Fin M) : |c*(v x-v y)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hgap x y) (abs_nonneg _)).trans (by linarith only [hc])
  have hθθ (x y : Fin M) : |θ*(v x-v y)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hgap x y) (abs_nonneg _)).trans (by linarith only [hθ])
  have hk : K+Fintype.card I ≤ M := by
    have h := Fintype.card_congr (Classical.choice inferInstance : PoolPositions K I O ≃ Fin M)
    simp [PoolPositions, Fintype.card_sum] at h
    omega
  have hmda : (m : ℝ)/d ≤ a := (div_le_iff₀ hd).2 (ha ▸ by exact_mod_cast (show m ≤ K+Fintype.card I by omega))
  have hz (i : Fin M) : |2*θ*v i| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := mul_le_mul_of_nonneg_left (hscore i) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg θ))
    exact h.trans (by linarith only [hθ])
  have hA : referenceMean (fun p => (A p)^2) ≤ Real.exp (4*a*θ^2) := by
    have h := ordered_pool_midpoint_exp (I := I) (O := O) S v (2*θ)
    simp only [ordered_pool_score_eq] at h
    have hR : referenceMean (fun p : P => Real.exp ((2*θ)*(∑ i ∈ referencePool p, v i))) =
        Window.expectation (Window.slice M (K+Fintype.card I))
          (fun U => Real.exp ((2*θ)*(∑ i ∈ U, v i))) := by
      have he := reference_pool_uniform (K := K) (I := I) (O := O)
        (fun U => Real.exp ((2*θ)*(∑ i ∈ U, v i)))
      simpa only [referenceMean, poolExpect, LinearMap.coe_mk, AddHom.coe_mk, mul_one, one_mul, Pi.one_apply, Window.expectation, Window.slice] using he
    rw [hR] at h
    have hAform : (fun p => (A p)^2) = fun p => Real.exp ((2*θ)*W p) := by
      funext p
      dsimp only [A]
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    rw [hAform]
    apply h.trans
    have hu := uniform_linear_score_exp M _ hM hk v a d (2*θ) hd ha hcenter hnorm hz
    change Window.expectation (Window.slice M (K+Fintype.card I))
      (fun U => Real.exp ((2*θ)*(∑ i ∈ U, v i))) ≤ _ at hu
    exact hu.trans_eq (by congr 1; ring)
  have hb : |2*b| * τ^2 ≤ |θ| *τ*(3/32) := by
    have ht : |θ*c + θ^2/2| ≤ |θ| *|c|+θ^2/2 := by
      have he := abs_add_le (θ*c) (θ^2/2)
      rwa [abs_mul, abs_of_nonneg (show 0 ≤ θ^2/2 by positivity)] at he
    rw [show 2*b = θ*c+θ^2/2 by dsimp [b]; ring]
    refine (mul_le_mul_of_nonneg_right ht (sq_nonneg τ)).trans ?_
    have hv := mul_le_mul_of_nonneg_left hc (mul_nonneg (abs_nonneg θ) hτ)
    have ht' := mul_le_mul_of_nonneg_left hθ (mul_nonneg (abs_nonneg θ) hτ)
    nlinarith only [hv, ht', sq_abs θ]
  have hclip : |2*b| * (60*τ^2) ≤ 1 := by
    nlinarith only [hb, hθ]
  have hbq : (2*b)^2*τ^2 ≤ θ^2*(3/32)^2 := by
    by_cases hτ' : τ = 0
    · rw [hτ', pow_two (0 : ℝ), mul_zero, mul_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · have hh : |2*b| *τ ≤ |θ| *(3/32) := by
        apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hτ (Ne.symm hτ'))
        nlinarith only [hb]
      have hs := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hτ) hh 2
      simpa only [mul_pow, sq_abs] using hs
  have hB : referenceMean (fun p => (B p)^2) ≤ Real.exp (66*a*θ^2) := by
    have hBform : (fun p => (B p)^2) = (fun p => Real.exp (-2*C) * Real.exp ((2*b)*Q p)) := by
      funext p
      dsimp only [B]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      norm_num
      ring
    rw [hBform, show (fun p : P => Real.exp (-2*C) * Real.exp ((2*b)*Q p)) =
        Real.exp (-2*C) • (fun p : P => Real.exp ((2*b)*Q p)) from rfl, map_smul, smul_eq_mul]
    simp_rw [hQ]
    rw [reference_squared_gap_exp_eq v (2*b) m hm (by omega)]
    refine (mul_le_mul_of_nonneg_left
      (normalized_squared_gap_sample_exp M v d τ (2*b) hd hscore hnorm hcenter m n₀ hn₀ hpop hcap hclip)
      (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hex : -2*C+(2*b)*(2*(m : ℝ)/d) = θ^2*(m/d) := by dsimp [b,C]; ring
    have hr := mul_le_mul_of_nonneg_right hbq (show 0 ≤ 7200*((m : ℝ)/d) by positivity)
    have hscale := mul_le_mul_of_nonneg_left hmda (sq_nonneg θ)
    let z : ℝ := θ^2*((m : ℝ)/d)
    have hz0 : 0 ≤ z := by dsimp [z]; positivity
    have hr' : 7200*(2*b)^2*τ^2*(m : ℝ)/d ≤ (64 : ℝ)*z := by
      rw [show 7200*(2*b)^2*τ^2*(m : ℝ)/d = (2*b)^2*τ^2*(7200*((m : ℝ)/d)) by ring]
      refine hr.trans ?_
      calc
        _ = (7200*(3/32)^2)*z := by dsimp [z]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hz0
    calc
      _ = z+7200*(2*b)^2*τ^2*(m : ℝ)/d := by dsimp only [z]; rw [← hex]; ring
      _ ≤ z+64*z := add_le_add (le_refl _) hr'
      _ ≤ _ := by linarith only [show z ≤ θ^2*a from hscale, hz0]
  have hbound : (referenceMean fun p => A p*B p)^2 ≤ (Real.exp (35*a*θ^2))^2 := by
    refine (reference_exp_cauchy A B).trans ?_
    refine (mul_le_mul hA hB ?_ (Real.exp_nonneg _)).trans_eq ?_
    · change (∑ p : P, (1 : ℝ)*(B p)^2)/(Fintype.card P : ℝ) ≥ 0
      apply div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
    · rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
  have hroot := (sq_le_sq.mp hbound).trans_eq (abs_of_nonneg (Real.exp_nonneg _))
  refine (le_trans ?_ ((le_abs_self _).trans hroot))
  have hs := ordered_pool_tilted_exp (I := I) (O := O) S v c θ hcc hθθ
  let L (p : P) := Real.exp (θ*orderedPoolScore v p) *
    ∏ j ∈ S, (1+c*(v (p (leftPosition j))-v (p (rightPosition j))))
  let R (p : P) := Real.exp (θ*W p+b*Q p)
  change referenceMean L ≤ referenceMean R at hs
  have hL : poolExpect (K := K) (I := I) (O := O)
      (fun U => Real.exp (θ*((∑ i ∈ U, v i)-c*m/d)))
      (fun p => ∏ j ∈ Finset.range m, (1+c*poolSlot v j p)) =
      Real.exp (-C)*referenceMean L := by
    change (∑ p : P, Real.exp (θ*((∑ i ∈ referencePool p, v i)-c*m/d)) *
        (∏ j ∈ Finset.range m, (1+c*poolSlot v j p))) / (Fintype.card P : ℝ) =
      Real.exp (-C)*((∑ p : P, (1 : ℝ)*L p)/(Fintype.card P : ℝ))
    rw [← mul_div_assoc, Finset.mul_sum]
    apply congrArg (fun z : ℝ => z/(Fintype.card P : ℝ))
    apply Finset.sum_congr rfl
    intro p _
    rw [hslot, ← ordered_pool_score_eq, mul_sub, Real.exp_sub]
    simp only [one_mul, L, C, Real.exp_neg, div_eq_mul_inv]
    ring
  have hR : (referenceMean fun p => A p*B p) = Real.exp (-C)*referenceMean R := by
    rw [← smul_eq_mul, ← map_smul]
    apply congrArg referenceMean
    funext p
    change Real.exp (θ*W p)*Real.exp (b*Q p-C) = Real.exp (-C)*Real.exp (θ*W p+b*Q p)
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)

end
end WindowMerge
