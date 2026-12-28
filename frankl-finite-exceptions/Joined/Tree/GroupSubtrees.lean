module

public import Joined.Tree.GroupedShape

@[expose] public section

open WindowMerge

namespace WindowTree

/-- All completed subtrees below the root fit the prescribed fraction
of the total size, and every split has child ratio at most four. -/
def CompletedNodesFit (q r : ℕ) : MergeShape → Prop :=
  MergeShape.rec (motive := fun _ => Prop)
    (fun k => q ≤ (.leaf k : MergeShape).rows ∧ 5*(.leaf k : MergeShape).rows ≤ 3*r)
    (fun l s hl hs => q ≤ (.split l s : MergeShape).rows ∧
      5*(.split l s : MergeShape).rows ≤ 3*r ∧ l.rows ≤ 4*s.rows ∧
      s.rows ≤ 4*l.rows ∧ hl ∧ hs)

theorem grouped_completed_nodes_fit (q r : ℕ) (t : MergeShape) (hg : GroupBranchGrowth q t)
    (ht : 5*t.rows ≤ 3*r) : CompletedNodesFit q r t := by
  induction t with
  | leaf k => exact ⟨hg,ht⟩
  | split l s ihl ihr =>
    change 5*l.rows ≤ 4*(l.rows+s.rows) ∧ 5*s.rows ≤ 4*(l.rows+s.rows) ∧
      GroupBranchGrowth q l ∧ GroupBranchGrowth q s at hg
    obtain ⟨gl,gs,gL,gR⟩ := hg
    have hrow : (.split l s : MergeShape).rows = l.rows+s.rows := rfl
    rw [hrow] at ht
    have hL := ihl gL (by omega)
    have hR := ihr gR (by omega)
    have hlq : q ≤ l.rows := by cases l <;> exact hL.1
    change q ≤ l.rows+s.rows ∧ 5*(l.rows+s.rows) ≤ 3*r ∧
      l.rows ≤ 4*s.rows ∧ s.rows ≤ 4*l.rows ∧ CompletedNodesFit q r l ∧ CompletedNodesFit q r s
    exact ⟨by omega,ht,by omega,by omega,hL,hR⟩

/-- The actual top two groups, and every completed subtree within them,
satisfy the finite size restrictions of the local law. -/
theorem grouped_root_subtrees_fit {r q : ℕ} (hq : 20 ≤ q) (hr : q*q ≤ r) :
    ∃ l s : MergeShape,
      groupedIntervalShape q (r%q) 0 (r/q) (r/q) = .split l s ∧
        CompletedNodesFit q r l ∧ CompletedNodesFit q r s := by
  obtain ⟨l,s,he,_,hl,hs⟩ := groupedIntervalShape_root hq hr
  have hq' : 0 < q := by omega
  have hn : 0 < r/q := hq'.trans_le ((Nat.le_div_iff_mul_le hq').mpr hr)
  have h := groupedIntervalShape_growth q (r%q) 0 (r/q) (r/q) (by omega) hn
  rw [he] at h
  change 5*l.rows ≤ 4*(l.rows+s.rows) ∧ 5*s.rows ≤ 4*(l.rows+s.rows) ∧
    GroupBranchGrowth q l ∧ GroupBranchGrowth q s at h
  exact ⟨l,s,he,grouped_completed_nodes_fit q r l h.2.2.1 hl,
    grouped_completed_nodes_fit q r s h.2.2.2 hs⟩

end WindowTree

namespace WindowTree

/-- Replacing a charge outside the feasible range has no effect on
either the internal or leaf sum of a feasible completed subtree. -/
theorem completed_node_charges_congr (q r : ℕ) (t : MergeShape) (hf : CompletedNodesFit q r t)
    (f g : MergeShape → ℝ)
    (h : ∀ u, q ≤ u.rows → 5*u.rows ≤ 3*r → f u = g u) :
    t.capBudget f = t.capBudget g ∧
      groupedLeafSum (fun k => f (.leaf k)) t = groupedLeafSum (fun k => g (.leaf k)) t := by
  induction t with
  | leaf k =>
    refine ⟨rfl,?_⟩
    exact h (.leaf k) hf.1 hf.2
  | split l s ihl ihr =>
    have hL := ihl hf.2.2.2.2.1
    have hS := ihr hf.2.2.2.2.2
    constructor
    · change l.capBudget f+s.capBudget f+f (.split l s) = l.capBudget g+s.capBudget g+g (.split l s)
      rw [hL.1,hS.1,h (.split l s) hf.1 hf.2.1]
    · change groupedLeafSum (fun k => f (.leaf k)) l+groupedLeafSum (fun k => f (.leaf k)) s =
        groupedLeafSum (fun k => g (.leaf k)) l+groupedLeafSum (fun k => g (.leaf k)) s
      rw [hL.2,hS.2]

end WindowTree
