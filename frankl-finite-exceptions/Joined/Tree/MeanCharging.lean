module

public import Joined.Tree.TreeMean

@[expose] public section

open WindowMerge

namespace WindowTree

/-- Maximum total of a per-row charge along any branch. -/
noncomputable def maximumBranchCharge (charge : MergeShape → ℝ) (tree : MergeShape) : ℝ :=
  MergeShape.rec (motive := fun _ => ℝ) (fun extra => charge (.leaf extra))
    (fun l r p q => charge (.split l r) + max p q) tree

/-- Weight a node charge by its number of rows. This is at most the
number of rows times the maximum sum of charges on a branch. -/
theorem bound_weighted_node_charges (tree : MergeShape) (charge : MergeShape → ℝ) :
    tree.capBudget (fun t => charge t * t.rows) +
      groupedLeafSum (fun extra => charge (.leaf extra) * (.leaf extra : MergeShape).rows) tree ≤
        maximumBranchCharge charge tree * tree.rows := by
  induction tree with
  | leaf extra =>
    simp [MergeShape.capBudget, groupedLeafSum, maximumBranchCharge, MergeShape.rows]
  | split l r ihL ihR =>
    have hL := mul_le_mul_of_nonneg_right
      (le_max_left (maximumBranchCharge charge l) (maximumBranchCharge charge r))
      (Nat.cast_nonneg l.rows : 0 ≤ (l.rows : ℝ))
    have hR := mul_le_mul_of_nonneg_right
      (le_max_right (maximumBranchCharge charge l) (maximumBranchCharge charge r))
      (Nat.cast_nonneg r.rows : 0 ≤ (r.rows : ℝ))
    simp only [MergeShape.capBudget, groupedLeafSum, maximumBranchCharge, MergeShape.rows, Nat.cast_add]
      at ihL ihR hL hR ⊢
    linarith

/-- Mean comparison after a realized tree has supplied the local cutoff
inequalities and the per-row branch bounds. The root has no merger cost:
its mean is the mean of the sum from the opposite orders. -/
theorem completed_tree_mean_bound (tree : MergeShape) (J q : ℕ) (hq : 0 < q)
    (hr : 0 < tree.rows) (mean charge : MergeShape → ℝ) (pairs : ℕ → ℝ)
    (μ gain correction : ℝ) (hg : 0 ≤ gain)
    (hpairs : (tree.rows : ℝ) ≤ 3 * groupedLeafSum pairs tree)
    (hleaf : ∀ extra, μ * (.leaf extra : MergeShape).rows + gain * pairs extra ≤
      mean (.leaf extra) + charge (.leaf extra) * (.leaf extra : MergeShape).rows)
    (hstep : ∀ x y, mean x + mean y ≤ mean (.split x y) + charge (.split x y) * (.split x y : MergeShape).rows)
    (hroot : mean tree ≤ ((J*tree.rows/q : ℕ) : ℝ)+1)
    (hbranch : maximumBranchCharge charge tree ≤ correction) :
    μ + gain/3 ≤ (J : ℝ)/q + 1/(tree.rows : ℝ) + correction := by
  let r := tree.rows
  let p := groupedLeafSum pairs tree
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hy : (r : ℝ)*(gain/3) ≤ p*gain := by
    have h := mul_le_mul_of_nonneg_right hpairs hg
    dsimp [r,p]
    linarith
  have hcost := (bound_weighted_node_charges tree charge).trans
    (mul_le_mul_of_nonneg_right hbranch hr'.le)
  have hmean := grouped_tree_mean tree mean (fun t => charge t*t.rows) pairs
    (fun extra => charge (.leaf extra)*(.leaf extra : MergeShape).rows) μ gain hleaf hstep
  have hbudget : ((J*r/q : ℕ) : ℝ) ≤ (J : ℝ)/q*r := by
    have h : ((J*r/q : ℕ) : ℝ) * q ≤ (J : ℝ) * r :=
      by exact_mod_cast Nat.div_mul_le_self (J*r) q
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hq').mpr h
  have hmain : (μ+gain/3) * r ≤ ((J : ℝ)/q + 1/(r : ℝ) + correction)*r := by
    have h : (1/(r : ℝ))*r = 1 := div_mul_cancel₀ _ hr'.ne'
    simp only [add_mul,h]
    dsimp [r,p] at *
    linarith only [hmean,hcost,hroot,hy,hbudget]
  exact le_of_mul_le_mul_right hmain hr'

end WindowTree
