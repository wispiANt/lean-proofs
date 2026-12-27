module

public import MidRank81Data
public import FastPrice

@[expose] public section

namespace TwoColours.Cells.MidRank81
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384
private theorem last0 : Fast.tree 80 strip0.lower strip0.upper strip0.last = true := by
  decide +kernel
theorem price0 : strip0.check 80 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) last0
private theorem last1 : Fast.tree 80 strip1.lower strip1.upper strip1.last = true := by
  decide +kernel
theorem price1 : strip1.check 80 = true :=
  Fast.strip_ok (by decide +kernel) last0 last1
private theorem last2 : Fast.tree 80 strip2.lower strip2.upper strip2.last = true := by
  decide +kernel
theorem price2 : strip2.check 80 = true :=
  Fast.strip_ok (by decide +kernel) last1 last2
private theorem last3 : Fast.tree 80 strip3.lower strip3.upper strip3.last = true := by
  decide +kernel
theorem price3 : strip3.check 80 = true :=
  Fast.strip_ok (by decide +kernel) last2 last3
private theorem last4 : Fast.tree 80 strip4.lower strip4.upper strip4.last = true := by
  decide +kernel
theorem price4 : strip4.check 80 = true :=
  Fast.strip_ok (by decide +kernel) last3 last4
private theorem last5 : Fast.tree 80 strip5.lower strip5.upper strip5.last = true := by
  decide +kernel
theorem price5 : strip5.check 80 = true :=
  Fast.strip_ok (by decide +kernel) last4 last5
private theorem last6 : Fast.tree 80 strip6.lower strip6.upper strip6.last = true := by
  decide +kernel
theorem price6 : strip6.check 80 = true :=
  Fast.strip_ok (by decide +kernel) last5 last6
theorem price7 : strip7.check 80 = true :=
  Fast.strip_ok (by decide +kernel) last6 (by decide +kernel)
theorem bookOK : atlas.check block.mesh = true := by
  simp only [PriceAtlas.check, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  rw [List.all_eq_true]
  intro i _
  obtain ⟨i, hi⟩ := i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact price0
  · exact price1
  · exact price2
  · exact price3
  · exact price4
  · exact price5
  · exact price6
  · exact price7

end TwoColours.Cells.MidRank81
