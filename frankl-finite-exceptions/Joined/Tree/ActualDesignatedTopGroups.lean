module

public import Joined.Tree.ActualMarkedNodeLikelihood
public import Joined.Tree.GroupedDepth

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators Pointwise

namespace WindowTree

/-- The top groups of the prescribed grouped bisection supply each
of the shape hypotheses required by the actual marked forest. -/
theorem actual_designated_top_groups {q r : ℕ} (hq : 20 ≤ q) (hr : q*q ≤ r) :
    ∃ t s : MergeShape, groupedIntervalShape q (r%q) 0 (r/q) (r/q) = .split t s ∧
      t.rows+s.rows = r ∧ 5*t.rows ≤ 3*r ∧ 5*s.rows ≤ 3*r ∧
      CompletedNodesFit q r t ∧ CompletedNodesFit q r s ∧
      CompletedDepthFit q t ∧ CompletedDepthFit q s ∧
      GroupBranchGrowth q t ∧ GroupBranchGrowth q s := by
  obtain ⟨t,s,he,hsum,ht,hs⟩ := groupedIntervalShape_root hq hr
  have hq₀ : 0 < q := by omega
  have hcount : 0 < r/q := hq₀.trans_le ((Nat.le_div_iff_mul_le hq₀).mpr hr)
  have hgro := groupedIntervalShape_growth q (r%q) 0 (r/q) (r/q) (by omega) hcount
  rw [he] at hgro
  change 5*t.rows ≤ 4*(t.rows+s.rows) ∧ 5*s.rows ≤ 4*(t.rows+s.rows) ∧
    GroupBranchGrowth q t ∧ GroupBranchGrowth q s at hgro
  have hdep := grouped_depth_fit q (r%q) 0 (r/q) (r/q) hq₀ hcount (by omega)
  rw [he] at hdep
  change 2^(.split t s : MergeShape).height ≤ 2*(.split t s : MergeShape).rows ∧
    CompletedDepthFit q t ∧ CompletedDepthFit q s at hdep
  exact ⟨t,s,he,hsum,ht,hs,grouped_completed_nodes_fit q r t hgro.2.2.1 ht,
    grouped_completed_nodes_fit q r s hgro.2.2.2 hs,hdep.2.1,hdep.2.2,hgro.2.2.1,hgro.2.2.2⟩

/-- A branch subnode inherits the size threshold checked for
every node of the completed tree. -/
theorem completed_branch_node_size (q r : ℕ) (t : MergeShape) (ht : CompletedNodesFit q r t)
    (p : List MergeShape) (hp : p ∈ completedBranches t)
    (v : MergeShape) (hv : v ∈ p) : q ≤ v.rows ∧ 5*v.rows ≤ 3*r := by
  induction t generalizing p with
  | leaf k =>
    simp only [completedBranches,List.mem_singleton] at hp
    subst p
    simp only [List.mem_singleton] at hv
    subst v
    exact ht
  | split l s ihl ihr =>
    obtain ⟨p',hp',rfl⟩ := List.mem_map.mp hp
    have ht₀ : q ≤ (.split l s : MergeShape).rows ∧ 5*(.split l s : MergeShape).rows ≤ 3*r := ⟨ht.1,ht.2.1⟩
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hp' with hl | hs
      · exact ihl ht.2.2.2.2.1 p' hl hv
      · exact ihr ht.2.2.2.2.2 p' hs hv
    · simp only [List.mem_singleton] at hv
      simpa only [hv] using ht₀

end WindowTree
