module

public import Joined.Tree.GroupBisection

@[expose] public section

open WindowMerge Finset

namespace WindowTree

/-- Sum a quantity attached to each leaf group, counting each occurrence. -/
noncomputable def groupedLeafSum (f : ℕ → ℝ) (tree : MergeShape) : ℝ :=
  MergeShape.rec (motive := fun _ => ℝ) f (fun _ _ x y => x + y) tree

/-- Summation of the local mean inequalities, charging each pair gain
once and both cap and merger losses at the node where they occur. -/
theorem grouped_tree_mean (tree : MergeShape) (mean loss : MergeShape → ℝ)
    (pairs leafLoss : ℕ → ℝ) (μ gain : ℝ)
    (hleaf : ∀ extra, μ * (.leaf extra : MergeShape).rows + gain * pairs extra ≤
      mean (.leaf extra) + leafLoss extra)
    (hstep : ∀ x y, mean x + mean y ≤ mean (.split x y) + loss (.split x y)) :
    μ * tree.rows + gain * groupedLeafSum pairs tree ≤
      mean tree + tree.capBudget loss + groupedLeafSum leafLoss tree := by
  induction tree with
  | leaf extra =>
    simpa [MergeShape.capBudget, groupedLeafSum] using hleaf extra
  | split l r ihL ihR =>
    have h := hstep l r
    simp only [MergeShape.rows, Nat.cast_add, MergeShape.capBudget, groupedLeafSum] at ihL ihR ⊢
    linarith

/-- Read the top children from opposite ends and divide the total mean
inequality by the row count. The integer root budget contributes the
two terms J/q and 1/r. -/
theorem root_mean_per_row (J q r pairCount : ℕ) (hq : 0 < q) (hr : 0 < r)
    (μ gain expenses C : ℝ) (hg : 0 ≤ gain)
    (hpairs : r ≤ 3*pairCount)
    (hroot : (r : ℝ)*μ + pairCount*gain ≤ ((J*r/q : ℕ) : ℝ)+1+expenses)
    (hexpenses : expenses ≤ (r : ℝ)*C) :
    μ + gain/3 ≤ (J : ℝ)/q + 1/(r : ℝ) + C := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hP : (r : ℝ) ≤ 3*pairCount := by exact_mod_cast hpairs
  have hg' : (r : ℝ)*(gain/3) ≤ pairCount*gain := by
    nlinarith only [mul_le_mul_of_nonneg_right hP hg]
  have hbudget : ((J*r/q : ℕ) : ℝ) ≤ (J : ℝ)/q*r := by
    have hN := Nat.div_mul_le_self (J*r) q
    have hN' : ((J*r/q : ℕ) : ℝ) * q ≤ (J : ℝ) * r := by exact_mod_cast hN
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hq').mpr hN'
  have h := show (μ+gain/3) * r ≤ ((J : ℝ)/q + 1/(r : ℝ) + C) * r by
    have h' : (1/(r : ℝ)) * r = 1 := div_mul_cancel₀ _ hr'.ne'
    simp only [add_mul, h']
    nlinarith only [hroot, hexpenses, hg', hbudget]
  exact le_of_mul_le_mul_right h hr'

/-- The 1.585 moment growth leaves a uniformly summable mean error
along a branch whose group sizes grow by a factor of at least 5/4. -/
theorem branch_moment_mean_sum (b : ℕ → ℕ) (err : ℕ → ℝ) (q d : ℕ)
    (C : ℝ) (hC : 0 ≤ C) (hq : 0 < q)
    (hgrowth : ∀ i ∈ range d, (q : ℝ)*(5/4)^i ≤ b i)
    (herr : ∀ i ∈ range d, err i ≤ C * (b i : ℝ)^(-83/200 : ℝ)) :
    (∑ i ∈ range d, err i) ≤
      C * (q : ℝ)^(-83/200 : ℝ) / (1 - (5/4 : ℝ)^(-83/200 : ℝ)) := by
  let ρ : ℝ := (5/4 : ℝ)^(-83/200 : ℝ)
  let A : ℝ := C * (q : ℝ)^(-83/200 : ℝ)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ' : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hgeom (k : ℕ) : (∑ i ∈ range k, ρ^i) * (1-ρ) = 1-ρ^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,add_mul,ih,pow_succ]; ring
  have hpoint (i : ℕ) (hi : i ∈ range d) : err i ≤ A*ρ^i := calc
    _ ≤ _ := herr i hi
    _ ≤ C * ((q : ℝ)*(5/4)^i)^(-83/200 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (mul_pos hq' (by positivity)) (hgrowth i hi) (by norm_num)) hC
    _ = _ := by
      rw [Real.mul_rpow hq'.le (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤5/4),
        mul_comm (i:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤5/4)]
      ring
  refine (sum_le_sum hpoint).trans ?_
  rw [← mul_sum]
  apply (le_div_iff₀ (sub_pos.mpr hρ')).mpr
  rw [mul_assoc, hgeom]
  exact mul_le_of_le_one_right hA (sub_le_self 1 (pow_nonneg hρ _))

end WindowTree
