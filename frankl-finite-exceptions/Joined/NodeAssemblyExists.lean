module

public import Joined.NodeGroupAssembly

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_assembly_exists (r q : ℕ) (hq : 20 ≤ q) (he : q%2 = 0) (hr : q ≤ r/q) :
    NodeAssembly q r (r/q) (r%2) := by
  obtain ⟨bs,hs,hl,hc,h,ht,_⟩ := artificial_row_grouping r q (by omega) he hr
  simpa only [hs,hl,hc] using (node_group_assembly hq he bs h ht).2.2.2

end Window.Pairs
