module

public import Mathlib.Basic.Real.Basic

@[expose] public section

-- Stable witnesses for numerals shared by definitions in separate solution modules.
-- Otherwise Lean can reuse a different declaration's auxiliary proof in Challenge.
namespace AMGMNumerals
scoped instance two : Nat.AtLeastTwo 2 := by infer_instance
scoped instance three : Nat.AtLeastTwo 3 := by infer_instance
scoped instance four : Nat.AtLeastTwo 4 := by infer_instance
scoped instance sixteen : Nat.AtLeastTwo 16 := by infer_instance
scoped instance fortyThree : Nat.AtLeastTwo 43 := by infer_instance
scoped instance eighteenFortyNine : Nat.AtLeastTwo 1849 := by infer_instance
end AMGMNumerals
