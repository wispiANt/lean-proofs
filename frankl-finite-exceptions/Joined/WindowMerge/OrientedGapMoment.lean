module

public import Joined.WindowMerge.OrientationEighthMoment
public import Joined.WindowMerge.PoolLinearOrientation
public import Joined.WindowMerge.ReferenceSquaredGap

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

abbrev OrientedGapMomentOrders (M : ℕ) := PoolPositions K I O ≃ Fin M

/-- Exponential comparison of the forward squared-gap sum with the
unordered squared-gap sum. Averaging the orientations gives half
the squared gap in the linear term. -/
theorem oriented_gap_exp_compare {M : ℕ} (v : Fin M → ℝ) (τ θ : ℝ)
    (hscore : ∀ i, |v i| ≤ τ) (hclip : |θ| * (4*τ^2) ≤ 1)
    (m : ℕ) (hm : m ≤ K) :
    referenceMean (fun p : OrientedGapMomentOrders (K := K) (I := I) (O := O) M =>
      Real.exp (θ*∑ j ∈ Finset.range m, (max (poolSlot v j p) 0)^2)) ≤
      referenceMean (fun p : OrientedGapMomentOrders (K := K) (I := I) (O := O) M =>
        Real.exp ((θ/2+θ^2*τ^2)*∑ j ∈ Finset.range m, (poolSlot v j p)^2)) := by
  let P := OrientedGapMomentOrders (K := K) (I := I) (O := O) M
  let S := slotSet K (Finset.range m)
  let g (_ : Fin K) (i j : Fin M) := Real.exp (θ*(max (v i-v j) 0)^2)
  have hS : Finset.range m ⊆ Finset.range K := Finset.range_subset_range.mpr hm
  have he (p : P) (j : Fin K) :
      poolSlot v j.val p = v (p (leftPosition j))-v (p (rightPosition j)) := by
    simp [poolSlot, leftPosition, rightPosition, j.isLt]
  have hsum (p : P) (f : ℝ → ℝ) :
      (∑ j ∈ Finset.range m, f (poolSlot v j p)) =
        ∑ j ∈ S, f (v (p (leftPosition j))-v (p (rightPosition j))) := by
    rw [← slotSet_map hS, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => congrArg f (he p j)
  simp_rw [hsum _ (fun x => (max x 0)^2), hsum _ (fun x => x^2), Finset.mul_sum, Real.exp_sum]
  have hsym := pool_order_product_symmetrize S (fun _ : P => (1 : ℝ)) g
    (fun _ _ _ => rfl)
  simp only [one_mul,g] at hsym
  rw [hsym]
  refine ref_exponential_mono _ _ fun p => ?_
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => ?_)
  let z := v (p (leftPosition j))-v (p (rightPosition j))
  let x := (max z 0)^2
  let y := (max (-z) 0)^2
  let b := θ/2+θ^2*τ^2
  have hsum' : x+y=z^2 := by
    rcases le_total 0 z with h | h
    · simp [x,y,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · simp [x,y,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  have hdiff : |x-y| = z^2 := by
    rcases le_total 0 z with h | h
    · simp [x,y,max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg (sq_nonneg z)]
    · simp [x,y,max_eq_right h,max_eq_left (neg_nonneg.mpr h), abs_of_nonneg (sq_nonneg z)]
  have hz : |z| ≤ 2*τ := by
    dsimp only [z]
    have h := abs_add_le (v (p (leftPosition j))) (-v (p (rightPosition j)))
    rw [← sub_eq_add_neg, abs_neg] at h
    linarith only [h,hscore (p (leftPosition j)),hscore (p (rightPosition j))]
  have hz2 : z^2 ≤ 4*τ^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs] at h
    nlinarith only [h]
  have hc : |θ*(x-y)| ≤ 1 := by
    rw [abs_mul, hdiff]
    exact (mul_le_mul_of_nonneg_left hz2 (abs_nonneg θ)).trans hclip
  have hpow : (x-y)^2 = z^2*z^2 := by
    rw [← sq_abs (x-y), hdiff, pow_two (z^2)]
  change (Real.exp (θ*x) + Real.exp (θ*(max
    (v (p (rightPosition j))-v (p (leftPosition j))) 0)^2))/2 ≤ Real.exp (b*z^2)
  rw [show v (p (rightPosition j))-v (p (leftPosition j)) = -z by dsimp [z]; ring]
  change (Real.exp (θ*x)+Real.exp (θ*y))/2 ≤ _
  have hp := tilted_pair_exp x y 0 θ (by simp) hc
  simp only [zero_mul, zero_div, zero_add, add_zero, one_mul, hsum', hpow] at hp
  refine hp.trans (Real.exp_le_exp.mpr ?_)
  dsimp [b]
  nlinarith only [mul_le_mul_of_nonneg_left hz2 (show 0 ≤ θ^2/4*z^2 by positivity)]

set_option maxHeartbeats 500000 in
/-- The oriented sum of squared forward gaps fluctuates on the `τ`
scale at fixed marked count. The bounds are uniform over the allowed
slot counts. -/
theorem oriented_gap_centered_exp {M : ℕ} [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ θ : ℝ) (hd : 0 < d) (hτ : 0 < τ) (hsmall : τ ≤ 1/60)
    (hscore : ∀ i, |v i| ≤ τ)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (hcenter : ∑ i, v i = 0)
    (m n₀ : ℕ) (hm : m ≤ K) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hcap : 2*m+n₀ ≤ M) (ha : (m : ℝ)/d ≤ a) (hθ : |θ| = 1/τ) :
    referenceMean (fun p : OrientedGapMomentOrders (K := K) (I := I) (O := O) M =>
      Real.exp (θ*((∑ j ∈ Finset.range m, (max (poolSlot v j p) 0)^2)-(m : ℝ)/d))) ≤
      Real.exp (7202*a) := by
  let P := OrientedGapMomentOrders (K := K) (I := I) (O := O) M
  let b := θ/2+θ^2*τ^2
  let C := -(θ*((m : ℝ)/d))
  have ht2 : θ^2*τ^2 = 1 := by
    rw [← sq_abs θ,hθ]
    field_simp
  have ht1 : |θ| * τ = 1 := by rw [hθ, div_mul_cancel₀ _ hτ.ne']
  have hclip : |θ| * (4*τ^2) ≤ 1 := by nlinarith only [ht1,hsmall]
  have hb : |b| * τ ≤ 1 := by
    have hh := abs_add_le (θ/2) (θ^2*τ^2)
    rw [abs_of_nonneg (show 0 ≤ θ^2*τ^2 by positivity),abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    have hb' : |b| ≤ |θ|/2+θ^2*τ^2 := hh
    nlinarith only [mul_le_mul_of_nonneg_right hb' hτ.le,
      show θ^2*τ^2*τ = τ by rw [ht2,one_mul], ht1, hsmall]
  have hbclip : |b| * (60*τ^2) ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hb hτ.le,hsmall]
  have hb2 : b^2*τ^2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (mul_nonneg (abs_nonneg b) hτ.le) hb 2
    simpa only [mul_pow,sq_abs,one_pow] using hh
  have hfac : (fun p : P => Real.exp (θ*((∑ j ∈ Finset.range m, (max (poolSlot v j p) 0)^2)-(m : ℝ)/d))) =
      Real.exp C • (fun p : P => Real.exp (θ*∑ j ∈ Finset.range m, (max (poolSlot v j p) 0)^2)) := by
    funext p
    rw [Pi.smul_apply, smul_eq_mul, ← Real.exp_add]
    congr 1
    dsimp [C]
    ring
  rw [hfac,map_smul,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (oriented_gap_exp_compare v τ θ hscore hclip m hm)
    (Real.exp_nonneg _)).trans ?_
  rw [reference_squared_gap_exp_eq v b m hm (by omega)]
  refine (mul_le_mul_of_nonneg_left
    (normalized_squared_gap_sample_exp M v d τ b hd hscore hnorm hcenter m n₀ hn₀ hpop hcap hbclip)
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh : C+b*(2*(m : ℝ)/d) = 2*((m : ℝ)/d) := by
    calc
      _ = 2*((m : ℝ)/d)*(θ^2*τ^2) := by dsimp [C,b]; ring
      _ = _ := by rw [ht2,mul_one]
  calc
    _ = 2*((m : ℝ)/d)+7200*b^2*τ^2*(m : ℝ)/d := by rw [← hh]; ring
    _ ≤ 2*((m : ℝ)/d)+7200*((m : ℝ)/d) := by
      have h := mul_le_mul_of_nonneg_right hb2 (show 0 ≤ 7200*((m : ℝ)/d) by positivity)
      apply add_le_add (le_refl _)
      calc
        _ = b^2*τ^2*(7200*((m : ℝ)/d)) := by ring
        _ ≤ _ := by simpa only [one_mul] using h
    _ ≤ _ := by linarith only [ha]

end
end WindowMerge
