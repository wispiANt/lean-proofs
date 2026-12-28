module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Window.Pairs
noncomputable section

/-- The finite mean accounting of the repaired §31.4b. Child slots
count every nonroot node exactly once, and the leaf means are total
offsets. Dividing by the total row count gives the intended weighting. -/
theorem artificial_tree_mean_accounting {ι : Type*} [DecidableEq ι]
    (nodes internal leaves : Finset ι) (root : ι) (mean cost : ι → ℝ)
    (left right : ι → ι)
    (hroot : root ∈ nodes)
    (hpart : internal ∪ leaves = nodes) (hdisj : Disjoint internal leaves)
    (hchildren : (∑ i ∈ internal, (mean (left i) + mean (right i))) =
      ∑ i ∈ nodes.erase root, mean i)
    (hlocal : ∀ i ∈ internal, mean (left i)+mean (right i) ≤ mean i+cost i)
    (r cap err : ℝ) (hr : 0 < r) (hcap : mean root ≤ r*cap)
    (hcost : (∑ i ∈ internal, cost i) ≤ r*err) :
    (∑ i ∈ leaves, mean i)/r ≤ cap+err := by
  have hs := sum_le_sum (s := internal) hlocal
  rw [hchildren, sum_add_distrib] at hs
  have hNodes := sum_union (f := mean) hdisj
  rw [hpart] at hNodes
  have hErase := sum_erase_add nodes mean hroot
  apply (div_le_iff₀ hr).mpr
  linarith only [hs,hNodes,hErase,hcap,hcost]

end
end Window.Pairs
