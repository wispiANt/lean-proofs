module

public import Joined.Tree.BranchFailures
public import Joined.Tree.MeanCharging

@[expose] public section

open Finset WindowMerge
open scoped BigOperators

namespace WindowTree

/-- The branches of a finite merge tree, from a completed leaf group
toward the root. Each occurrence of a shape is represented. -/
noncomputable def completedBranches (tree : MergeShape) : List (List MergeShape) :=
  MergeShape.rec (motive := fun _ => List (List MergeShape)) (fun r => [ [.leaf r] ])
    (fun l r p q => (p ++ q).map (fun path => path ++ [.split l r])) tree

private theorem maximum_branch_attained (tree : MergeShape) (f : MergeShape → ℝ) :
    ∃ path ∈ completedBranches tree, maximumBranchCharge f tree = (path.map f).sum := by
  induction tree with
  | leaf r => exact ⟨[.leaf r], by simp [completedBranches], by simp [maximumBranchCharge]⟩
  | split l r ihL ihR =>
    obtain ⟨p,hp,heqP⟩ := ihL
    obtain ⟨q,hq,heqQ⟩ := ihR
    rcases le_total (maximumBranchCharge f l) (maximumBranchCharge f r) with h | h
    · refine ⟨q ++ [.split l r], ?_, ?_⟩
      · exact List.mem_map.mpr ⟨q,List.mem_append_right _ hq,rfl⟩
      · change f (.split l r) + max (maximumBranchCharge f l) (maximumBranchCharge f r) = _
        rw [max_eq_right h, heqQ]
        simp only [ List.map_append,
          List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        ring
    · refine ⟨p ++ [.split l r], ?_, ?_⟩
      · exact List.mem_map.mpr ⟨p,List.mem_append_left _ hp,rfl⟩
      · change f (.split l r) + max (maximumBranchCharge f l) (maximumBranchCharge f r) = _
        rw [max_eq_left h, heqP]
        simp only [ List.map_append,
          List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        ring

private theorem sum_map_getD (path : List MergeShape) (f : MergeShape → ℝ) :
    (path.map f).sum = ∑ i ∈ range path.length, f (path.getD i (.leaf 0)) := by
  induction path with
  | nil => simp
  | cons t ts ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ih]
    simp [add_comm]

/-- The cost on a completed branch from the mean errors and the
two bad-pool bounds. This charge can be used with recursively selected caps. -/
theorem completed_branch_charge_bound (tree : MergeShape) (J q B : ℕ)
    (hq : 0 < q) (hJ : 2 ≤ J) (failure err : MergeShape → ℝ)
    (M A C c κ δ : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hκ : 0 < κ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hsmall : δ^(κ/2) ≤ 1/2) (hB : 2 ≤ (κ/2)*B)
    (hgrowth : ∀ path ∈ completedBranches tree, ∀ i ∈ range path.length,
      (q : ℝ)*(5/4)^i ≤ (path.getD i (.leaf 0)).rows ∧ i ≤ (path.getD i (.leaf 0)).rows)
    (herr : ∀ t, err t ≤ A*(t.rows : ℝ)^(-83/200 : ℝ))
    (hpoly : ∀ t, failure t ≤ 16*(δ/(t.rows : ℝ)^(J-1)) + C*t.rows*δ^(1+c) + 18*(t.rows : ℝ)^2*δ^2)
    (hexp : ∀ t, B ≤ t.rows → failure t ≤ δ^(κ*t.rows)) :
    maximumBranchCharge (fun t => err t+2*M*failure t) tree ≤
      A*(q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))+
        2*M*(80*(δ/(q : ℝ)^(J-1))+((C*B+18*(B : ℝ)^2)*B+2)*δ^(1+min c 1)) := by
  let charge t := err t+2*M*failure t
  change maximumBranchCharge charge tree ≤ _
  obtain ⟨path,hpath,hmax⟩ := maximum_branch_attained tree charge
  rw [hmax, sum_map_getD]
  let b (i : ℕ) : ℕ := (path.getD i (.leaf 0)).rows
  let p (i : ℕ) : ℝ := failure (path.getD i (.leaf 0))
  let e (i : ℕ) : ℝ := err (path.getD i (.leaf 0))
  have he := branch_moment_mean_sum b e q path.length A hA hq
    (fun i hi => (hgrowth path hpath i hi).1) (fun i _ => herr (path.getD i (.leaf 0)))
  have hp := branch_failure_sum hq hJ b p C c κ δ hC hκ hδ hδ₁ hsmall hB
    (fun i hi => (hgrowth path hpath i hi).1) (fun i hi => (hgrowth path hpath i hi).2)
    (fun i _ => hpoly (path.getD i (.leaf 0))) (fun i _ hb => hexp (path.getD i (.leaf 0)) hb)
  change (∑ i ∈ range path.length, (e i + 2*M*p i)) ≤ _
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add he (mul_le_mul_of_nonneg_left hp (by positivity))

/-- The realized local inequalities imply the finite mean estimate of
§25.2. The probabilistic inputs are the local greedy mean bounds, the
actual bad-pool bounds, and the moment envelope along each branch. The
root cost can include the final comparison with the opposite orders. -/
theorem completed_branch_mean_bound (tree : MergeShape) (J q B : ℕ) (hq : 0 < q)
    (hJ : 2 ≤ J) (hr : 0 < tree.rows)
    (mean failure err : MergeShape → ℝ) (pairs : ℕ → ℝ)
    (μ gain M A C c κ δ : ℝ) (hgain : 0 ≤ gain) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hκ : 0 < κ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hsmall : δ^(κ/2) ≤ 1/2) (hB : 2 ≤ (κ/2)*B)
    (hpairs : (tree.rows : ℝ) ≤ 3*groupedLeafSum pairs tree)
    (hleaf : ∀ extra, μ*(.leaf extra : MergeShape).rows + gain*pairs extra ≤
      mean (.leaf extra) + (err (.leaf extra)+2*M*failure (.leaf extra))*(.leaf extra : MergeShape).rows)
    (hstep : ∀ x y, mean x+mean y ≤ mean (.split x y) +
      (err (.split x y)+2*M*failure (.split x y))*(.split x y : MergeShape).rows)
    (hroot : mean tree ≤ ((J*tree.rows/q : ℕ) : ℝ)+1)
    (hgrowth : ∀ path ∈ completedBranches tree, ∀ i ∈ range path.length,
      (q : ℝ)*(5/4)^i ≤ (path.getD i (.leaf 0)).rows ∧ i ≤ (path.getD i (.leaf 0)).rows)
    (herr : ∀ t, err t ≤ A*(t.rows : ℝ)^(-83/200 : ℝ))
    (hpoly : ∀ t, failure t ≤ 16*(δ/(t.rows : ℝ)^(J-1)) + C*t.rows*δ^(1+c) + 18*(t.rows : ℝ)^2*δ^2)
    (hexp : ∀ t, B ≤ t.rows → failure t ≤ δ^(κ*t.rows)) :
    μ + gain/3 ≤ (J : ℝ)/q + 1/(tree.rows : ℝ) +
      (A*(q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ)) +
        2*M*(80*(δ/(q : ℝ)^(J-1))+((C*B+18*(B : ℝ)^2)*B+2)*δ^(1+min c 1))) := by
  let charge t := err t + 2*M*failure t
  apply completed_tree_mean_bound tree J q hq hr mean charge pairs μ gain _ hgain hpairs hleaf hstep hroot
  exact completed_branch_charge_bound tree J q B hq hJ failure err M A C c κ δ
    hM hA hC hκ hδ hδ₁ hsmall hB hgrowth herr hpoly hexp

end WindowTree
