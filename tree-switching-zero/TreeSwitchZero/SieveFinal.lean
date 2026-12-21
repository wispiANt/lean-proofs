module

public import TreeSwitchZero.SieveCover
public import TreeSwitchZero.SieveFive
public import TreeSwitchZero.SieveSix
public import TreeSwitchZero.SieveLower
public import TreeSwitchZero.SieveSeven
public import TreeSwitchZero.SieveEight
public import TreeSwitchZero.SieveNine
public import TreeSwitchZero.SieveTen
public import TreeSwitchZero.SieveEleven

@[expose] public section


/-! Every order-22 shape passing both necessary screens has a certified
classification. The order split is by its largest branch. -/
namespace TreeSwitchZero.Enumeration
open CensusCheck

theorem finish22 : ∀ t ∈ shapes 22, selected 22 t = true → Passes 22 (model t) →
    Classified representatives (model t) := by
  apply coverBands
  intro m lo hi
  interval_cases m
  · exact testedBand (by decide) test5_5
  · exact splitBand (k := 5) (testedBand (by decide) test6_5)
      (testedBand (by decide) test6_6)
  · exact splitBand (k := 6) (testedBand (by decide) test7_6)
      (testedBand (by decide) band_seven_top)
  · exact splitBand (k := 6) (testedBand (by decide) test8_6)
      (splitBand (k := 7) (testedBand (by decide) test8_7) (testedBand (by decide) test8_8))
  · exact splitBand (k := 7) (testedBand (by decide) test9_7)
      (testedBand (by decide) test9_9)
  · exact testedBand (by decide) test10_10
  · exact wholeBand test11_11

end TreeSwitchZero.Enumeration
