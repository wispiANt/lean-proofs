module

public import Joined.WindowMerge.PairReveal

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Exponential moment of the sum over an ordered sequence of disjoint
pairs, exposed by drawing a uniform ordered pair from the remaining labels. -/
def pairSampleExp {α : Type*} [DecidableEq α] (f : α → α → ℝ) (θ : ℝ) :
    ℕ → Finset α → ℝ
  | 0, _ => 1
  | k+1, U => (∑ i ∈ U, ∑ j ∈ U.erase i, Real.exp (θ*f i j) *
      pairSampleExp f θ k ((U.erase i).erase j)) / ((U.card : ℝ)*((U.card : ℝ)-1))

/-- Iterating the one-pair estimate gives a quadratic MGF bound centered
at the exact initial pair mean times the number of draws. -/
theorem pair_sample_exp_bound {α : Type*} [DecidableEq α]
    (f : α → α → ℝ) (hf : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0)
    (B Q θ : ℝ) (hB : ∀ i j, 0 ≤ f i j ∧ f i j ≤ B) (hθ : |θ| *(15*B) ≤ 1)
    (m n₀ : ℕ) (hn₀ : 6 ≤ n₀) (U : Finset α) (hU : 2*m+n₀ ≤ U.card)
    (hQ : ∀ V ⊆ U, n₀ ≤ V.card → pairPopulationMean V f ≤ Q) :
    pairSampleExp f θ m U ≤ Real.exp
      (θ*(m : ℝ)*pairPopulationMean U f+225*θ^2*B*Q*(m : ℝ)) := by
  let C := 225*θ^2*B*Q
  change pairSampleExp f θ m U ≤ Real.exp (θ*(m : ℝ)*pairPopulationMean U f+C*m)
  induction m generalizing U with
  | zero => simp [pairSampleExp]
  | succ m ih =>
    let n : ℝ := U.card
    let c := n*(n-1)
    let q := pairPopulationMean U f
    let μ := θ*((m+1 : ℕ) : ℝ)*q+C*m
    have hn : 6 ≤ n := by dsimp [n]; exact_mod_cast (show 6 ≤ U.card by omega)
    have hc : 0 < c := mul_pos (by linarith) (by linarith)
    have hstep (i : α) (hi : i ∈ U) (j : α) (hj : j ∈ U.erase i) :
        Real.exp (θ*f i j) * pairSampleExp f θ m ((U.erase i).erase j) ≤
          Real.exp μ * Real.exp (θ*(f i j-q+
            (m : ℝ)*(pairPopulationMean ((U.erase i).erase j) f-q))) := by
      have hs := (Finset.erase_subset j (U.erase i)).trans (Finset.erase_subset i U)
      have h1 := Finset.card_erase_add_one hi
      have h2 := Finset.card_erase_add_one hj
      refine (mul_le_mul_of_nonneg_left
        (ih _ (by omega) (fun V hV hcard => hQ V (hV.trans hs) hcard)) (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [μ, Nat.cast_add, Nat.cast_one]
      ring
    have he := pair_reveal_exp_bound U f hf hd (by omega) (m : ℝ) B θ (Nat.cast_nonneg _)
      (by exact_mod_cast (show 2*m ≤ U.card by omega)) hB hθ
    change (∑ i ∈ U, ∑ j ∈ U.erase i, Real.exp (θ*(f i j-q+
      (m : ℝ)*(pairPopulationMean ((U.erase i).erase j) f-q)))) / c ≤
      Real.exp (225*θ^2*B*q) at he
    have hB0 : 0 ≤ B := by
      obtain ⟨i, _⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
      exact ((hB i i).1).trans (hB i i).2
    change (∑ i ∈ U, ∑ j ∈ U.erase i, Real.exp (θ*f i j) *
      pairSampleExp f θ m ((U.erase i).erase j)) / c ≤ _
    have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hstep i hi j hj
    simp only [← Finset.mul_sum] at hsum
    refine (div_le_div_of_nonneg_right hsum hc.le).trans ?_
    rw [mul_div_assoc]
    have hex : Real.exp (225*θ^2*B*q) ≤ Real.exp C := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hQ U (Finset.Subset.refl _) (by omega)) (by positivity))
    refine (mul_le_mul_of_nonneg_left (he.trans hex) (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    simp only [μ, C, Nat.cast_add, Nat.cast_one]
    ring

private theorem squared_gap_double_sum {α : Type*} (U : Finset α) (v : α → ℝ) :
    (∑ i ∈ U, ∑ j ∈ U, (v i-v j)^2) =
      2*(U.card : ℝ)*(∑ i ∈ U, (v i)^2) - 2*(∑ i ∈ U, v i)^2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The squared-gap fluctuation in §12.3, for a fixed number of marked
pairs drawn sequentially without replacement. -/
theorem normalized_squared_gap_sample_exp (M : ℕ) (v : Fin M → ℝ)
    (d τ θ : ℝ) (hd : 0 < d) (hscore : ∀ i, |v i| ≤ τ)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (hcenter : ∑ i, v i = 0)
    (m n₀ : ℕ) (hn₀ : 6 ≤ n₀) (hM : M ≤ 2*n₀) (hcap : 2*m+n₀ ≤ M)
    (hθ : |θ| * (60*τ^2) ≤ 1) :
    pairSampleExp (fun i j => (v i-v j)^2) θ m Finset.univ ≤
      Real.exp (θ*(2*m/d)+7200*θ^2*τ^2*(m : ℝ)/d) := by
  let f (i j : Fin M) := (v i-v j)^2
  have hf (i j : Fin M) : f i j = f j i := by dsimp [f]; ring
  have hdiag (i : Fin M) : f i i = 0 := by simp [f]
  have hB (i j : Fin M) : 0 ≤ f i j ∧ f i j ≤ 4*τ^2 := by
    refine ⟨sq_nonneg _, ?_⟩
    have hgap : |v i-v j| ≤ 2*τ := by
      have h := abs_add_le (v i) (-v j)
      rw [← sub_eq_add_neg, abs_neg] at h
      linarith only [h, hscore i, hscore j]
    have h := pow_le_pow_left₀ (abs_nonneg _) hgap 2
    rw [sq_abs] at h
    dsimp [f]
    linarith only [h]
  have hV (V : Finset (Fin M)) (hV : n₀ ≤ V.card) : pairPopulationMean V f ≤ 8/d := by
    let n : ℝ := V.card
    have hn : 6 ≤ n := by dsimp [n]; exact_mod_cast (hn₀.trans hV)
    have hn0 : 0 < n := by linarith
    have hM' : (M : ℝ) ≤ 2*n := by
      dsimp [n]
      exact_mod_cast (show M ≤ 2*V.card by omega)
    have hnorm' : d*(∑ i ∈ V, (v i)^2) ≤ (M : ℝ)-1 := by
      rw [← hnorm]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V) (fun i _ _ => sq_nonneg _)) hd.le
    have hsum : (∑ i ∈ V, (v i)^2) ≤ 4*(n-1)/d := by
      apply (le_div_iff₀ hd).2
      linarith only [hnorm', hM', hn]
    change (∑ i ∈ V, ∑ j ∈ V, (v i-v j)^2)/(n*(n-1)) ≤ _
    rw [squared_gap_double_sum]
    change (2*n*(∑ i ∈ V, (v i)^2)-2*(∑ i ∈ V, v i)^2)/(n*(n-1)) ≤ _
    apply (div_le_div_iff₀ (mul_pos hn0 (by linarith)) hd).2
    have hprod := mul_le_mul_of_nonneg_left hnorm' (show 0 ≤ 2*n by positivity)
    have hlin := mul_le_mul_of_nonneg_left (show (M : ℝ)-1 ≤ 4*(n-1) by linarith only [hM', hn])
      (show 0 ≤ 2*n by positivity)
    nlinarith only [hprod, hlin, mul_nonneg hd.le (sq_nonneg (∑ i ∈ V, v i))]
  have hmean : pairPopulationMean (Finset.univ : Finset (Fin M)) f = 2/d := by
    unfold pairPopulationMean f
    rw [squared_gap_double_sum, hcenter, Finset.card_univ, Fintype.card_fin]
    have hM' : (6 : ℝ) ≤ M := by exact_mod_cast (show 6 ≤ M by omega)
    field_simp [show (M : ℝ) ≠ 0 by linarith, show (M : ℝ)-1 ≠ 0 by linarith]
    nlinarith only [congrArg (fun x : ℝ => (2*(M : ℝ))*x) hnorm]
  refine (pair_sample_exp_bound f hf hdiag (4*τ^2) (8/d) θ hB (by nlinarith only [hθ])
    m n₀ hn₀ Finset.univ (by simpa using hcap) (fun V _ hcard => hV V hcard)).trans_eq ?_
  rw [hmean]
  congr 1
  ring

end
end WindowMerge
