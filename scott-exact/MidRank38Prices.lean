module

public import MidRank38Data
public import FastPrice

@[expose] public section

namespace TwoColours.Cells.MidRank38
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384
theorem price0 : strip0.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price1 : strip1.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price2 : strip2.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price3 : strip3.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price4 : strip4.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price5 : strip5.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price6 : strip6.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price7 : strip7.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price8 : strip8.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price9 : strip9.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price10 : strip10.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price11 : strip11.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price12 : strip12.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price13 : strip13.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price14 : strip14.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price15 : strip15.check 37 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bookOK : atlas.check block.mesh = true := by
  simp only [PriceAtlas.check, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  rw [List.all_eq_true]
  intro i _
  obtain ⟨i, hi⟩ := i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact price0
  · exact price1
  · exact price2
  · exact price3
  · exact price4
  · exact price5
  · exact price6
  · exact price7
  · exact price8
  · exact price9
  · exact price10
  · exact price11
  · exact price12
  · exact price13
  · exact price14
  · exact price15

end TwoColours.Cells.MidRank38
