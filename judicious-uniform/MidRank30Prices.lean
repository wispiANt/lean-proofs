module

public import MidRank30Data
public import FastPrice

@[expose] public section

namespace TwoColours.Cells.MidRank30
open Reduced
set_option maxHeartbeats 160000000
set_option maxRecDepth 16384
theorem price0 : strip0.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price1 : strip1.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price2 : strip2.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price3 : strip3.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price4 : strip4.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price5 : strip5.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price6 : strip6.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price7 : strip7.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price8 : strip8.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price9 : strip9.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price10 : strip10.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price11 : strip11.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price12 : strip12.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price13 : strip13.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price14 : strip14.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price15 : strip15.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price16 : strip16.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price17 : strip17.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price18 : strip18.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price19 : strip19.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price20 : strip20.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price21 : strip21.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price22 : strip22.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price23 : strip23.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price24 : strip24.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price25 : strip25.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price26 : strip26.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price27 : strip27.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem price28 : strip28.check 29 = true :=
  Fast.strip_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bookOK : atlas.check block.mesh = true := by
  simp only [PriceAtlas.check, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  rw [List.all_eq_true]
  intro i _
  obtain ⟨i, hi⟩ := i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact price16
  · exact price17
  · exact price18
  · exact price19
  · exact price20
  · exact price21
  · exact price22
  · exact price23
  · exact price24
  · exact price25
  · exact price26
  · exact price27
  · exact price28

end TwoColours.Cells.MidRank30
