module

public import TreeSwitchZero.BatchFilter

@[expose] public section

namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem first_batch {n : ℕ} (h : n ∈ [5,6,7,9,11]) : Batch n := by
  apply clear
  exact (show ∀ i ∈ [5,6,7,9,11], ∀ t ∈ shortlist i, t ∈ accepted by decide +kernel) n h

end TreeSwitchZero.Enumeration
